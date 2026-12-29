module

public import Frontier.BoundaryFunctional

@[expose] public section

/-! Bounds for arbitrary local scalar tests of the inverse displacement. -/

open Set Filter MeasureTheory MeasureTheory.Measure Metric LiMath.Analysis
open scoped Topology NNReal ENNReal
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian Crossing.Alex

variable {n : ℕ} {K E : Set (Model.X n)} {p T : Model.X n → Model.X n}
    {φ Φ ψ β J f : Model.X n → ℝ} {H U : Model.X n → Model.X n →L[ℝ] Model.X n}
    {B C R : ℝ≥0} {Y : ℕ → Model.X n → Model.X n} {v w : Model.X n} {M L : ℝ}

variable {a : Model.X n} {s c d Q : ℝ} {D : Set (Model.X n)}

/-- Test the true inverse at one scale by passing through the two independent
smoothings. The norm bound concerns only a fixed slope ball. -/
theorem inverse_boundary_test (he : Bornology.IsBounded E) (hp : Model.finitePerimeter E)
    (hd : TransportDefect K E p Φ ψ H U β J)
    (ht : TransportConclusion volume K E p φ Φ ψ H U C R)
    (hT : LipschitzWith B T)
    (hf : ContDiff ℝ 1 f) (hk : HasCompactSupport f) (ha : tsupport f ⊆ ball a (s / 2))
    (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1)
    (hM : 0 < M) (hm : ∀ y, |f y| ≤ M)
    (hs : 0 < s) (hb : ∀ y ∈ ball a s, ‖gradient ψ y‖ ≤ L)
    (hc : 0 < c) (hmargin : ∀ z : Model.X n, ‖z‖ ≤ L → ‖normal z‖ + c ≤ 1)
    (hQ : 0 < Q) (hZ : ∀ z, ‖z‖ ≤ L → ‖T z‖ + B ≤ Q) :
    IntegrableOn (fun y => fderiv ℝ f y v * inner ℝ (T (gradient ψ y)) w) E ∧
    IntegrableOn (fun y => f y * inner ℝ (fderiv ℝ T (gradient ψ y) (U y v)) w) E ∧
    |(∫ y in E, fderiv ℝ f y v * inner ℝ (T (gradient ψ y)) w) +
      (∫ y in E, f y * inner ℝ (fderiv ℝ T (gradient ψ y) (U y v)) w)| ≤
      M * Q * (inverseLoss E ψ U / c) + M * (B : ℝ) * W L ^ 3 * inverseLoss E ψ U := by
  obtain ⟨u,hu,hloc⟩ := local_gradient_sequence ht.backward.1 ht.backward.2 hs hb
  obtain ⟨Y,hY⟩ := exists_lip_smoothing hT
  obtain ⟨hi,hl,hi',hl'⟩ := hY.outer_pairings hT hd ht hv w hf hk hM.le hm
  have hcut (X) (hx : Model.test X (ball a (s/2))) :=
    inverse_loss_controls_test he hp ht.backward.1 ht.backward.2 ht.inverse_hessian.2
      hs hb hc hmargin hx
  refine ⟨hi,hi',le_of_tendsto (hl.add hl').abs (Eventually.of_forall fun j => ?_)⟩
  refine inner_boundary_test_defect he hp hu ht.inverse_hessian.2 hf hk ha hv hw
    hM hm hloc (hY.C1 j) (hY.lip j) hc hQ ?_ hcut
  intro z hz
  apply le_trans _ (hZ z hz)
  have h : dist (Y j z) (T z) ≤ (B:ℝ) :=
    (hY.error _ _).trans (div_le_self B.2 (by simp))
  rw [dist_eq_norm] at h
  exact (norm_le_insert' _ _).trans (add_le_add le_rfl h)

/-- Centering by the ball center avoids a constant growing under target
translations. There is no hypothesis on the interior of the target. -/
theorem displacement_boundary_test (he : Bornology.IsBounded E) (hp : Model.finitePerimeter E)
    (hd : TransportDefect K E p Φ ψ H U β J)
    (ht : TransportConclusion volume K E p φ Φ ψ H U C R)
    (hT : LipschitzWith B T)
    (hf : ContDiff ℝ 1 f) (ha : tsupport f ⊆ ball a (s / 2))
    (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1)
    (hM : 0 < M) (hm : ∀ y, |f y| ≤ M)
    (hs : 0 < s) (hb : ∀ y ∈ ball a s, ‖gradient ψ y‖ ≤ L)
    (hc : 0 < c) (hmargin : ∀ z : Model.X n, ‖z‖ ≤ L → ‖normal z‖ + c ≤ 1)
    (hQ : 0 < Q) (hZ : ∀ z, ‖z‖ ≤ L → ‖T z‖ + B ≤ Q) :
    IntegrableOn (fun y => fderiv ℝ f y v * inner ℝ (T (gradient ψ y) - (y - a)) w) E ∧
    IntegrableOn (fun y => f y * inner ℝ (fderiv ℝ T (gradient ψ y) (U y v) - v) w) E ∧
    |(∫ y in E, fderiv ℝ f y v * inner ℝ (T (gradient ψ y) - (y - a)) w) +
      (∫ y in E, f y * inner ℝ (fderiv ℝ T (gradient ψ y) (U y v) - v) w)| ≤
      M * ((Q + s/2) / c + (B : ℝ) * W L ^ 3) * inverseLoss E ψ U := by
  have hk : HasCompactSupport f := HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall a (s/2)) ((subset_tsupport f).trans (ha.trans ball_subset_closedBall))
  obtain ⟨hi,hj,h⟩ := inverse_boundary_test he hp hd ht hT hf hk ha hv hw hM hm hs hb
    hc hmargin hQ hZ
  have hcut (X) (hx : Model.test X (ball a (s/2))) :=
    inverse_loss_controls_test he hp ht.backward.1 ht.backward.2 ht.inverse_hessian.2
      hs hb hc hmargin hx
  have h' := boundary_directional_pairing (Z := fun y => y - a) hc hM (half_pos hs)
    hcut hf hk ha hm (contDiff_id.sub contDiff_const)
    (fun y hy => by rw [← dist_eq_norm]; exact (mem_ball.mp hy).le) hv hw
  have hid (y) : fderiv ℝ (fun z => z - a) y = ContinuousLinearMap.id ℝ (Model.X n) :=
    ((hasFDerivAt_id (𝕜 := ℝ) y).sub_const a).fderiv
  simp only [hid,ContinuousLinearMap.id_apply] at h'
  obtain ⟨hi',hj',hb'⟩ := h'
  simp only [inner_sub_left, mul_sub] at hi' hb' ⊢
  refine ⟨hi.sub hi',hj.sub hj',?_⟩
  rw [integral_sub hi hi',integral_sub hj hj',sub_add_sub_comm]
  refine (abs_sub _ _).trans ((add_le_add h hb').trans_eq ?_)
  ring

end Crossing.Contact
end
