module

public import Frontier.WeightedShift

@[expose] public section

/-! Pairwise comparison of arbitrary interior test averages. -/
open Set Filter Metric MeasureTheory MeasureTheory.Measure
open scoped Topology ENNReal
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {Ω : Set (Model.X n)}
  {μ : Measure (Model.X n × Model.X n)} [IsFiniteMeasure μ]
  {a f g : Model.X n → ℝ}

theorem integral_shifted_product (μ : Measure (Model.X n × Model.X n)) [IsFiniteMeasure μ]
    (ha : Continuous a) (hs : HasCompactSupport a)
    (hf : Continuous f) (hc : HasCompactSupport f)
    (hg : Continuous g) (hk : HasCompactSupport g) :
    (∫ v, ∫ p, a p.2 * (f (p.1 + v) * g p.1) ∂μ) =
      (∫ x, f x) * ∫ p, a p.2 * g p.1 ∂μ := by
  let H := fun (p : Model.X n × Model.X n) (v : Model.X n) =>
    (a p.2 * g p.1) * f (p.1+v)
  have hm : Continuous (Function.uncurry H) := by unfold Function.uncurry H; fun_prop
  have hb : Integrable (fun p => a p.2 * g p.1) μ := by
    obtain ⟨C,hC⟩ := hs.exists_bound_of_continuous ha
    obtain ⟨D,hD⟩ := hk.exists_bound_of_continuous hg
    refine (integrable_const (C*D)).mono' ?_ (ae_of_all μ fun p => ?_)
    · exact ((ha.comp continuous_snd).mul (hg.comp continuous_fst)).aestronglyMeasurable
    · rw [norm_mul]
      exact mul_le_mul (hC _) (hD _) (norm_nonneg _) ((norm_nonneg _).trans (hC 0))
  have hi : Integrable (Function.uncurry H) (μ.prod volume) := by
    apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
    constructor
    · refine ae_of_all μ fun p => ?_
      exact ((measurePreserving_add_left volume p.1).integrable_comp_of_integrable
        (hf.integrable_of_hasCompactSupport hc)).const_mul (a p.2 * g p.1)
    · simp only [Function.uncurry, H, norm_mul, integral_const_mul,
        integral_add_left_eq_self (fun x => ‖f x‖)]
      simpa only [norm_mul] using (hb.norm.mul_const (∫ x, ‖f x‖))
  calc
    _ = ∫ v, ∫ p, H p v ∂μ := by
      refine integral_congr_ae (ae_of_all _ fun v => integral_congr_ae (ae_of_all μ fun p => ?_))
      unfold H
      ring
    _ = ∫ p, (∫ v, H p v) ∂μ := (integral_integral_swap (f := H) hi).symm
    _ = _ := by
      simp only [H,integral_const_mul,integral_add_left_eq_self,integral_mul_const]
      exact mul_comm _ _

theorem HorizontalConstant.pair (hz : HorizontalConstant μ a Ω)
    (ha : Continuous a) (hs : HasCompactSupport a) (hΩ : Convex ℝ Ω)
    (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) (hfo : tsupport f ⊆ Ω)
    (hg : ContDiff ℝ 1 g) (hk : HasCompactSupport g) (hgo : tsupport g ⊆ Ω) :
    (∫ x, f x) * (∫ p, a p.2 * g p.1 ∂μ) =
      (∫ x, g x) * ∫ p, a p.2 * f p.1 ∂μ := by
  rw [← integral_shifted_product μ ha hs hf.continuous hc hg.continuous hk,
    ← integral_shifted_product μ ha hs hg.continuous hk hf.continuous hc]
  let H := fun v => ∫ p, a p.2 * (g (p.1+v)* f p.1) ∂μ
  refine Eq.trans ?_ (integral_neg_eq_self (μ := volume) H)
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  refine (hz.overlap ha hs hΩ hf hc hfo hg hgo v).trans ?_
  exact integral_congr_ae (ae_of_all μ fun p => congrArg (a p.2 * ·) (mul_comm _ _))

end Crossing.Contact
end
