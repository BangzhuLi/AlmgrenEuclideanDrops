module

public import Frontier.OuterTransfer
public import Frontier.AlignedCost

@[expose] public section

/-! The squared exterior height is controlled by the truncated transport
cost at the very same translation. -/
open Set Filter MeasureTheory Metric
open scoped Topology ENNReal
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K E : Set (Model.X n)} {Y : Model.X n → Model.X n}

theorem outerHeight_sq_integrable (hn : 1 ≤ n) (hk : Model.body K)
    (he : volume E ≠ ⊤) (u : Model.X n) :
    IntegrableOn (fun y => (outerHeight K u y)^2) E := by
  have ht := outerHeight_integrable hn hk he u
  apply (integrableOn_const (C := (1:ℝ)) he).mono' (ht.aemeasurable.pow_const 2).aestronglyMeasurable
  filter_upwards with y
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have h : outerHeight K u y ∈ Icc (0:ℝ) 1 :=
    ⟨le_min zero_le_one (le_max_left _ _),min_le_left _ _⟩
  exact (pow_le_pow_left₀ h.1 h.2 2).trans_eq (one_pow _)

theorem outerHeight_sq_le_trunc (hn : 1 ≤ n) (hk : Model.body K)
    (he : volume E ≠ ⊤) (hy : AEMeasurable Y (volume.restrict K))
    (hp : (volume.restrict K).map Y = volume.restrict E) (u : Model.X n) :
    (∫ y in E, (outerHeight K u y)^2) ≤ ∫ x in K, min 1 (‖Y x-x-u‖^2) := by
  have hf := outerHeight_sq_integrable hn hk he u
  rw [IntegrableOn,← hp] at hf
  rw [← hp,integral_map hy hf.aestronglyMeasurable]
  refine integral_mono_ae (hf.comp_aemeasurable hy)
    (trunc_displacement_integrable hk.1.measure_ne_top hy u) ?_
  filter_upwards [ae_restrict_mem hk.1.measurableSet] with x hx
  have hle := lipschitzWith_iff_norm_sub_le.mp (signedSupport_lipschitz hn hk) (Y x-u) x
  rw [NNReal.coe_one,one_mul,Real.norm_eq_abs,show Y x-u-x = Y x-x-u by abel] at hle
  have h : signedSupport K (Y x-u) ≤ ‖Y x-x-u‖ := by
    linarith only [(abs_le.mp hle).2,(signedSupport_nonpos_iff hn hk).mpr hx]
  have h₀ : 0 ≤ outerHeight K u (Y x) := le_min zero_le_one (le_max_left _ _)
  exact le_min ((pow_le_pow_left₀ h₀ (min_le_left _ _) 2).trans_eq (one_pow _))
    (pow_le_pow_left₀ h₀ ((min_le_right _ _).trans (max_le (norm_nonneg _) h)) 2)

end Crossing.Contact
end
