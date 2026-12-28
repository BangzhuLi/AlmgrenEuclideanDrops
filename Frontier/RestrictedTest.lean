import Frontier.SymmDiffLSC
import Frontier.MovingCost

/-! Bounded continuous tests on restrictions of Lebesgue measure.
No fixed containing ball is needed for convergence in symmetric difference. -/
open Set Filter MeasureTheory MeasureTheory.Measure
open scoped Topology ENNReal NNReal
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {S : ℕ → Set (Model.X n)} {K : Set (Model.X n)}

/-- Bounded tests see a discrepancy at most their sup norm times the
symmetric difference. Eventual finiteness of that difference suffices. -/
theorem restricted_test_of_symmDiff (hk : MeasurableSet K)
    (hs : ∀ j, MeasurableSet (S j)) (hK : volume K ≠ ⊤)
    (hS : ∀ j, volume (S j) ≠ ⊤)
    (hd : Tendsto (fun j => volume (symmDiff (S j) K)) atTop (𝓝 0))
    (f : BoundedContinuousFunction (Model.X n) ℝ) :
    Tendsto (fun j => ∫ x in S j, f x) atTop (𝓝 (∫ x in K, f x)) := by
  have hI (A : Set (Model.X n)) (ha : MeasurableSet A) (h : volume A ≠ ⊤) :
      Integrable (A.indicator (fun x => f x)) volume := by
    apply (integrable_indicator_iff ha).mpr
    exact (integrableOn_const (C := ‖f‖) h).mono' f.continuous.aestronglyMeasurable
      (Eventually.of_forall fun x => f.norm_coe_le_norm x)
  have hl : Tendsto (fun j => ‖f‖ * volume.real (symmDiff (S j) K)) atTop (𝓝 0) := by
    simpa only [Measure.real, Function.comp_apply, ENNReal.toReal_zero, mul_zero] using
      ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hd).const_mul ‖f‖
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun j => norm_nonneg _) ?_ hl
  filter_upwards [hd.eventually_lt_const ENNReal.zero_lt_top] with j hj
  let d := fun x => (S j).indicator (fun x => f x) x - K.indicator (fun x => f x) x
  have hz : ∀ x, x ∉ symmDiff (S j) K → d x = 0 := by
    intro x hx
    by_cases h : x ∈ S j
    · have hxK : x ∈ K := by
        by_contra h'
        exact hx (mem_symmDiff.mpr (Or.inl ⟨h,h'⟩))
      simp only [d,indicator_of_mem h,indicator_of_mem hxK,sub_self]
    · have hxK : x ∉ K := fun h' => hx (mem_symmDiff.mpr (Or.inr ⟨h',h⟩))
      simp only [d,indicator_of_notMem h,indicator_of_notMem hxK,sub_self]
  rw [← integral_indicator (hs j), ← integral_indicator hk,
    ← integral_sub (hI _ (hs j) (hS j)) (hI _ hk hK)]
  change ‖∫ x, d x ∂volume‖ ≤ _
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  apply norm_setIntegral_le_of_norm_le_const hj
  intro x hx
  rcases mem_symmDiff.mp hx with ⟨ha,hb⟩ | ⟨ha,hb⟩
  · simpa only [d, indicator_of_mem ha, indicator_of_notMem hb, sub_zero] using
      f.norm_coe_le_norm x
  · simpa only [d, indicator_of_mem ha, indicator_of_notMem hb, zero_sub, norm_neg] using
      f.norm_coe_le_norm x

end Crossing.Contact
end
