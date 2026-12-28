import Frontier.PlanClamp
import Frontier.PlanTail

/-! An integrated approximation estimate uniform over all couplings,
including arbitrary singular plans. -/
open Set MeasureTheory Filter Metric Crossing.Alex
open scoped Topology
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {S E : Set (Model.X n)} {R T L : ℝ}
    {f g b : Model.X n → ℝ} {π : Measure (Model.X n × Model.X n)}

theorem plan_grad_integrable
    (hf : ∀ x ∈ closedBall 0 R, ‖gradient f x‖ ≤ L)
    (hg : ∀ x ∈ closedBall 0 R, ‖gradient g x‖ ≤ L) :
    IntegrableOn (fun x => ‖gradient f x-gradient g x‖) (closedBall 0 R) := by
  have hi : Integrable (fun _ => L+L) (volume.restrict (closedBall (0 : Model.X n) R)) :=
    integrableOn_const (isCompact_closedBall _ _).measure_ne_top
  refine hi.mono' ((gradient_measurable _).sub (gradient_measurable _)).norm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_closedBall] with x hx
  rw [norm_norm]
  exact (norm_sub_le _ _).trans (add_le_add (hf x hx) (hg x hx))

theorem plan_clip_integral (hR : 0 ≤ R) (hL : 0 ≤ L) (hT : 0 ≤ T)
    (hf : ConvexOn ℝ univ f) (hs : IsCompact S) (hsub : S ⊆ closedBall 0 R)
    (he : MeasurableSet E) (hi : IntegrableOn id E) (hπ : Model.coupling S E π)
    (ha : ∀ x ∈ closedBall 0 R, ‖gradient f x‖ ≤ L)
    (hb : ∀ x ∈ closedBall 0 R, ‖gradient b x‖ ≤ L)
    (hc : Integrable (fun z => planClip (L*(T+R)) (Model.linearCost b z)) π) :
    |(∫ z, Model.linearCost f z ∂π) - ∫ z, planClip (L*(T+R)) (Model.linearCost b z) ∂π| ≤
      (T+R)*(∫ x in closedBall 0 R, ‖gradient f x-gradient b x‖)
        + 3*L*(∫ y in E, max (‖y‖-T) 0) := by
  let e := fun x => ‖gradient f x - gradient b x‖
  let d := fun y : Model.X n => max (‖y‖-T) 0
  have hd := plan_grad_integrable ha hb
  obtain ⟨hu,hu'⟩ := lift_marginal_integral (g := e) measurable_fst hπ.2.1 (hd.mono_set hsub)
  obtain ⟨hv,hv'⟩ := lift_marginal_integral (g := d) measurable_snd hπ.2.2 (plan_tail_integrable hi hT)
  have hx := (coupling_linear_identity hf hs he hi hπ).1
  rw [← integral_sub hx hc,← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  refine (integral_mono_ae (hx.sub hc).norm
    ((hu.const_mul (T+R)).add (hv.const_mul (3*L))) ?_).trans ?_
  · filter_upwards [coupling_ae_product hs.measurableSet he hπ] with z hz
    have hz' := hsub hz.1
    rw [Real.norm_eq_abs]
    exact plan_gradient_clip_bound (T := T) (y := z.2) hL (show ‖z.1‖ ≤ R by simpa using hz')
      (ha z.1 hz') (hb z.1 hz')
  · simp only [Pi.add_apply]
    rw [integral_add (hu.const_mul (T+R)) (hv.const_mul (3*L)),integral_const_mul,
      integral_const_mul,hu',hv']
    exact add_le_add (mul_le_mul_of_nonneg_left (setIntegral_mono_set hd
      (Eventually.of_forall fun _ => norm_nonneg _) (Eventually.of_forall fun _ hx => hsub hx))
      (add_nonneg hT hR)) le_rfl

end Crossing.Contact
end
