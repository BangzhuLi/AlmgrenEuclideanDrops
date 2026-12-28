import Frontier.GraphHolder

/-! Interior convergence of derivatives from a common modulus
for the derivatives and uniform convergence of values. -/
open Set Filter Metric MeasureTheory LiMath.Analysis
open scoped Topology ContDiff NNReal ENNReal
noncomputable section
namespace Crossing.Contact

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] {r s t δ β M : ℝ}
  {F G : X → Y}

/-- One increment simultaneously controls all unit directions. -/
theorem chart_derivative_estimate (ht : 0 < t) (hgap : t ≤ r - s) (hδ : 0 ≤ δ)
    (hf : ∀ z ∈ ball (0:X) r, DifferentiableAt ℝ F z)
    (hg : ∀ z ∈ ball (0:X) r, DifferentiableAt ℝ G z)
    (hclose : ∀ z ∈ ball (0:X) r, ‖F z - G z‖ ≤ δ * t)
    (hmod : ∀ x ∈ ball (0:X) s, ∀ y ∈ closedBall x t,
      ‖fderiv ℝ F y - fderiv ℝ F x‖ ≤ δ ∧ ‖fderiv ℝ G y - fderiv ℝ G x‖ ≤ δ)
    (x : X) (hx : x ∈ ball (0:X) s) : ‖fderiv ℝ F x - fderiv ℝ G x‖ ≤ 4 * δ := by
  have hsub : closedBall x t ⊆ ball (0:X) r := by
    intro y hy
    rw [mem_closedBall] at hy
    rw [mem_ball] at hx ⊢
    exact (dist_triangle y x 0).trans_lt (by linarith only [hy,hx,hgap])
  have hx' : x ∈ closedBall x t := mem_closedBall_self ht.le
  refine ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity) ?_
  intro v hv
  let y := x + t • v
  have hn : ‖y-x‖ = t := by
    rw [show y-x = t • v from add_sub_cancel_left _ _,norm_smul_of_nonneg ht.le,hv,mul_one]
  have hy : y ∈ closedBall x t := by rw [mem_closedBall,dist_eq_norm,hn]
  have h₁ := (convex_closedBall x t).norm_image_sub_le_of_norm_fderiv_le'
    (fun z hz => hf z (hsub hz)) (fun z hz => (hmod x hx z hz).1) hx' hy
  have h₂ := (convex_closedBall x t).norm_image_sub_le_of_norm_fderiv_le'
    (fun z hz => hg z (hsub hz)) (fun z hz => (hmod x hx z hz).2) hx' hy
  have h₃ : ‖(F y - F x) - (G y - G x)‖ ≤ δ*t + δ*t := by
    rw [sub_sub_sub_comm]
    exact (norm_sub_le _ _).trans (add_le_add (hclose _ (hsub hy)) (hclose _ (hsub hx')))
  rw [hn] at h₁ h₂
  apply le_of_mul_le_mul_left _ ht
  rw [← norm_smul_of_nonneg ht.le,← map_smul,← show y-x = t • v from add_sub_cancel_left _ _]
  change ‖fderiv ℝ F x (y-x) - fderiv ℝ G x (y-x)‖ ≤ _
  refine (norm_sub_le_norm_sub_add_norm_sub _ (F y - F x) _).trans ?_
  apply (add_le_add ((norm_sub_rev _ _).trans_le h₁)
    ((norm_sub_le_norm_sub_add_norm_sub _ (G y-G x) _).trans (add_le_add h₃ h₂))).trans
  exact le_of_eq (by ring)

end Crossing.Contact
end