import Frontier.CenteredPlan
import Frontier.CenteredIntegral

/-! Estimate the unnormalized, barycenter-adjusted first transport cost by
the exterior first moment and exterior mass relative to any translation.
There is no hypothesis that a best translation is attained. -/
open Set MeasureTheory Filter
open scoped ENNReal
noncomputable section
namespace Crossing.Contact

variable {n : ℕ} {K E B D : Set (Model.X n)}
  {ν : Measure (Model.X n × Model.X n)} {R : ℝ}

theorem coupling_outer_first_moment (hb : MeasurableSet B) (hr : ∀ x ∈ B, ‖x‖ ≤ R)
    (hd : IntegrableOn id D) (hν : Model.coupling B D ν) (p : Model.X n) :
    (∫ z, ‖z.2 - p - z.1‖ ∂ν) ≤ (∫ y in D, ‖y-p‖) + R * volume.real D := by
  let _ := hν.1
  have h₀ : ∀ᵐ z ∂ν, z.1 ∈ B := by
    apply ae_of_ae_map measurable_fst.aemeasurable
    rw [hν.2.1]
    exact ae_restrict_mem hb
  have h₁ : Integrable (fun y => ‖y-p‖) (ν.map Prod.snd) := by
    have hi : Integrable id (ν.map Prod.snd) := by rw [hν.2.2]; exact hd
    exact (hi.sub (integrable_const _)).norm
  have h₂ : Integrable (fun z => ‖z.2-p‖) ν := h₁.comp_measurable measurable_snd
  have h₃ : Integrable (fun z => ‖z.2-p‖ + R) ν := h₂.add (integrable_const _)
  have h₄ : ∀ᵐ z ∂ν, ‖z.2 - p - z.1‖ ≤ ‖z.2-p‖ + R := by
    filter_upwards [h₀] with z hz
    exact (norm_sub_le _ _).trans (add_le_add le_rfl (hr _ hz))
  have h₅ : Integrable (fun z => z.2 - p - z.1) ν :=
    h₃.mono' (by fun_prop) h₄
  refine (integral_mono_ae h₅.norm h₃ h₄).trans_eq ?_
  have hmass : ν.real univ = volume.real D := by
    rw [Measure.real,Measure.real,← Measure.restrict_apply_univ (μ := volume) D,
      ← hν.2.2,Measure.map_apply measurable_snd MeasurableSet.univ,preimage_univ]
  rw [integral_add h₂ (integrable_const _),
    ← integral_map measurable_snd.aemeasurable h₁.aestronglyMeasurable,hν.2.2,
    integral_const,hmass,smul_eq_mul,mul_comm]

theorem centeredCost_le_exterior (hk : Model.body K) (hc : Model.center K = 0)
    (he : MeasurableSet E) (hv : volume E = volume K) (hi : IntegrableOn id E)
    {R : ℝ} (hr : ∀ x ∈ K, ‖x‖ ≤ R) (t : Model.X n) :
    Model.centeredCost K E ≤ ENNReal.ofReal
      (2*(∫ y in E \ ((fun x => x+t) '' K), ‖y - Model.center E‖) +
        2*R*volume.real (E \ ((fun x => x+t) '' K))) := by
  obtain ⟨μ,ν,_,hν,hπ,ht⟩ := translated_overlap_plan hk he hv t
  obtain ⟨_,hb,_⟩ := translated_overlap_split hk he hv t
  obtain ⟨hj,hz⟩ := coupling_centered_moment hk hc hv hi hπ
  have ht' : ∀ᵐ z ∂μ, z.2 - Model.center E - z.1 = t - Model.center E := by
    filter_upwards [ht] with z hz'
    rw [hz']
    abel
  have hcost := norm_cost_le_double_remainder hj hz ht'
  have hrest := coupling_outer_first_moment hb (fun x hx => hr x hx.1)
    (hi.mono_set sdiff_subset) hν (Model.center E)
  unfold Model.centeredCost
  apply iInf_le_of_le (μ+ν)
  apply iInf_le_of_le hπ
  rw [← ofReal_integral_eq_lintegral_ofReal hj.norm (Eventually.of_forall fun _ => norm_nonneg _)]
  exact ENNReal.ofReal_le_ofReal
    (hcost.trans ((mul_le_mul_of_nonneg_left hrest (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)))

end Crossing.Contact
end
