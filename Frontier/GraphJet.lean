module

public import Frontier.FrozenAffine

@[expose] public section

/-! Difference quotients of first order jets on the two nested scales
used for the interior regularity step. -/
open Set Metric MeasureTheory LiMath.Analysis
open scoped Topology NNReal ContDiff
noncomputable section
namespace Crossing.Contact

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] {D : Set X}
  {V : X → Y} {z x e : X} {M t : ℝ}

def graphDQ (V : X → Y) (e : X) (t : ℝ) (z : X) :=
  (t^8)⁻¹ • (V (z + t^8 • e) - V z)

structure GraphJet (V : X → Y) (D : Set X) (M : ℝ) : Prop where
  diff : ∀ z ∈ D, DifferentiableAt ℝ V z
  bound : ∀ z ∈ D, ‖fderiv ℝ V z‖ ≤ M
  mod8 : ∀ x ∈ D, ∀ y ∈ D, ∀ t : ℝ, 0 < t → t ≤ 1 →
    ‖y-x‖ ≤ t^8 → ‖fderiv ℝ V y - fderiv ℝ V x‖ ≤ M * t^7
  mod4 : ∀ x ∈ D, ∀ y ∈ D, ∀ t : ℝ, 0 < t → t ≤ 1 →
    ‖y-x‖ ≤ 3*t^4 → ‖fderiv ℝ V y - fderiv ℝ V x‖ ≤ M * t^3

theorem graphDQ_hasFDerivAt (h : GraphJet V D M) (hz : z ∈ D) (he : z + t^8 • e ∈ D) :
    HasFDerivAt (graphDQ V e t) ((t^8)⁻¹ • (fderiv ℝ V (z+t^8 • e) - fderiv ℝ V z)) z := by
  have hd : HasFDerivAt (fun y => y + t^8 • e) (ContinuousLinearMap.id ℝ X) z :=
    (hasFDerivAt_id z).add_const _
  have hc : HasFDerivAt (fun y => V (y + t^8 • e)) (fderiv ℝ V (z+t^8 • e)) z :=
    ((h.diff _ he).hasFDerivAt.comp z hd)
  exact (hc.sub (h.diff _ hz).hasFDerivAt).const_smul _

theorem graphDQ_shift (he : ‖e‖ ≤ 1) (t : ℝ) (z : X) :
    z + t^8 • e ∈ closedBall z (t^8) := by
  rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul_of_nonneg (by positivity)]
  exact mul_le_of_le_one_right (by positivity) he

theorem graphDQ_approx (h : GraphJet V D M) (hM : 0 ≤ M) (he : ‖e‖ ≤ 1)
    (ht : 0 < t) (ht1 : t ≤ 1) (hi : closedBall z (t^8) ⊆ D) :
    ‖graphDQ V e t z - fderiv ℝ V z e‖ ≤ M * t^7 := by
  let J := fderiv ℝ V z
  let U := fun y => V y - J y
  have hz : z ∈ closedBall z (t^8) := mem_closedBall_self (by positivity)
  have hs := graphDQ_shift he t z
  have hd (y : X) (hy : y ∈ closedBall z (t^8)) :
      DifferentiableAt ℝ U y := (h.diff y (hi hy)).sub J.differentiableAt
  have hb (y : X) (hy : y ∈ closedBall z (t^8)) :
      ‖fderiv ℝ U y‖ ≤ M * t^7 := by
    change ‖fderiv ℝ (V - ⇑J) y‖ ≤ _
    rw [fderiv_sub (h.diff y (hi hy)) J.differentiableAt,J.fderiv]
    exact h.mod8 z (hi hz) y (hi hy) t ht ht1 (by rwa [← dist_eq_norm,← mem_closedBall])
  have hmv := (convex_closedBall _ _).norm_image_sub_le_of_norm_fderiv_le hd hb hz hs
  rw [add_sub_cancel_left,norm_smul_of_nonneg (by positivity)] at hmv
  have hj : t^8 • (graphDQ V e t z - fderiv ℝ V z e) = U (z+t^8 • e)-U z := by
    unfold graphDQ U J
    rw [smul_sub,smul_inv_smul₀ (by positivity),map_add,map_smul]
    abel
  apply le_of_mul_le_mul_left _ (by positivity : 0 < t^8)
  rw [← norm_smul_of_nonneg (by positivity : 0 ≤ t^8),hj,mul_comm (t^8)]
  exact hmv.trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by positivity) he)
    (by positivity))

theorem graphDQ_deriv_bound (h : GraphJet V D M) (he : ‖e‖ ≤ 1)
    (ht : 0 < t) (ht1 : t ≤ 1) (hi : closedBall z (t^8) ⊆ D) :
    ‖fderiv ℝ (graphDQ V e t) z‖ ≤ M / t := by
  have hz := hi (mem_closedBall_self (by positivity))
  have hs := hi (graphDQ_shift he t z)
  rw [(graphDQ_hasFDerivAt h hz hs).fderiv]
  refine (norm_smul_of_nonneg (by positivity : 0 ≤ (t^8)⁻¹)
    (fderiv ℝ V (z+t^8 • e) - fderiv ℝ V z)).le.trans ?_
  refine (mul_le_mul_of_nonneg_left
    (h.mod8 _ hz _ hs t ht ht1 (by
      rw [← dist_eq_norm]
      exact mem_closedBall.mp (graphDQ_shift he t z))) (by positivity : 0 ≤ (t^8)⁻¹)).trans_eq ?_
  field_simp

omit [NormedSpace ℝ X] in
theorem graphDQ_local (ht : 0 < t) (ht1 : t ≤ 1) (hi : closedBall x (3*t^4) ⊆ D)
    (hz : z ∈ closedBall x (2*t^4)) : closedBall z (t^8) ⊆ D := by
  have hp : t^8 ≤ t^4 := pow_le_pow_of_le_one ht.le ht1 (by decide)
  intro y hy
  apply hi
  rw [mem_closedBall] at hy hz ⊢
  exact (dist_triangle y z x).trans (by linarith only [hy,hz,hp])

theorem graphDQ_lipschitz (h : GraphJet V D M) (he : ‖e‖ ≤ 1)
    (ht : 0 < t) (ht1 : t ≤ 1) (hi : closedBall x (3*t^4) ⊆ D) :
    LipschitzOnWith (Real.toNNReal (M/t)) (graphDQ V e t) (closedBall x (2*t^4)) := by
  apply (convex_closedBall _ _).lipschitzOnWith_of_nnnorm_fderiv_le (𝕜 := ℝ)
  · intro z hz
    have hk := graphDQ_local ht ht1 hi hz
    exact (graphDQ_hasFDerivAt h (hk (mem_closedBall_self (by positivity)))
      (hk (graphDQ_shift he t z))).differentiableAt
  intro z hz
  rw [← NNReal.coe_le_coe,coe_nnnorm]
  exact (graphDQ_deriv_bound h he ht ht1 (graphDQ_local ht ht1 hi hz)).trans
    (Real.le_coe_toNNReal _)

end Crossing.Contact
end
