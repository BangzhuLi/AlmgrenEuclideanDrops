import Frontier.FiniteShift

/-! No normalization of the measures. Tightness gives one compact test
set, and positivity is needed only for a single cluster measure. -/
open Set Filter Metric MeasureTheory MeasureTheory.Measure
open scoped Topology ENNReal NNReal
noncomputable section
namespace Crossing.Contact.Alignment
variable {X V : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [T2Space X] [NormedAddCommGroup V]
  {F : X → V} {μ : Measure X} [IsFiniteMeasure μ]

theorem shiftGain_far (hF : Continuous F) {D : Set X} (hD : IsCompact D)
    {R : ℝ} (hb : ∀ x ∈ D, ‖F x‖ ≤ R) {u : V} (hu : R+1 ≤ ‖u‖) :
    (∫ x, shiftGain F u x ∂μ) ≤ μ.real Dᶜ := by
  have hcmp (x : X) : shiftGain F u x ≤ Dᶜ.indicator (fun _ => (1:ℝ)) x := by
    by_cases hx : x ∈ D
    · have hr : 1 ≤ ‖F x - u‖ := by
        rw [norm_sub_rev]
        exact le_trans (by linarith only [hb x hx,hu] : 1 ≤ ‖u‖-‖F x‖) (norm_sub_norm_le _ _)
      rw [indicator_of_notMem (notMem_compl_iff.mpr hx)]
      unfold shiftGain
      rw [min_eq_left (by nlinarith : 1 ≤ ‖F x - u‖^2),sub_self]
    · rw [indicator_of_mem (show x ∈ Dᶜ from hx)]
      exact sub_le_self _ (le_min zero_le_one (sq_nonneg _))
  have hm := hD.measurableSet.compl
  have h := integral_mono (shiftGain_integrable (μ := μ) hF u)
    ((integrable_const _).indicator hm) hcmp
  simpa only [integral_indicator hm,setIntegral_const,smul_eq_mul,mul_one] using h

theorem shiftGain_confinement [SecondCountableTopology X] {π : ℕ → FiniteMeasure X} {ν : FiniteMeasure X} {l : Filter ℕ}
    (hF : Continuous F) (ht : IsTightMeasureSet (range fun j => (π j).toMeasure))
    (hp : Tendsto π l (𝓝 ν)) (hn : ν.toMeasure ≠ 0) :
    ∃ R : ℝ, ∀ᶠ j in l, ∀ u : V,
      (∀ t, (∫ z, min 1 (‖F z-u‖^2) ∂(π j).toMeasure) ≤
        ∫ z, min 1 (‖F z-t‖^2) ∂(π j).toMeasure) → ‖u‖ ≤ R := by
  obtain ⟨t,ht'⟩ := shiftGain_pos hF hn
  let ε := (∫ z, shiftGain F t z ∂ν.toMeasure)/2
  have he : 0 < ε := half_pos ht'
  have ha : ε < ∫ z, shiftGain F t z ∂ν.toMeasure := half_lt_self ht'
  obtain ⟨D,hD,hb⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp
    ht (ENNReal.ofReal ε) (ENNReal.ofReal_pos.mpr he)
  obtain ⟨R,hR⟩ := (hD.image hF).isBounded.exists_norm_le
  refine ⟨R+1,?_⟩
  filter_upwards [(shiftGain_limit hF hp t).eventually (lt_mem_nhds ha)] with j hj
  intro u hmin
  by_contra! hu
  have hg : (∫ z, shiftGain F t z ∂(π j).toMeasure) ≤
      ∫ z, shiftGain F u z ∂(π j).toMeasure := by
    rw [shiftGain_eq hF,shiftGain_eq hF]
    exact sub_le_sub_left (hmin t) _
  have hu' := shiftGain_far (μ := (π j).toMeasure) hF hD
    (fun x hx => hR (F x) (mem_image_of_mem F hx)) hu.le
  exact hj.not_ge (hg.trans (hu'.trans
    ((ENNReal.toReal_mono ENNReal.ofReal_ne_top (hb _ (mem_range_self j))).trans
      (ENNReal.toReal_ofReal he.le).le)))

end Crossing.Contact.Alignment
end
