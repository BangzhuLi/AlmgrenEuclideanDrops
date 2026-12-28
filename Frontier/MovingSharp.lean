import Frontier.MetricFrame

/-! Paper I, Lemma 7.2. The Hilbert–Schmidt square is the trace
of the adjoint times the map. Trace invariance identifies the excess
with the trace of the positive symmetric conjugate minus dimension. -/
noncomputable section
namespace Crossing.MetricOT
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] {G H S R : Module.End ℝ X}

theorem inverse_square_coercive (hs : S.IsSymmetric)
    (hsg : S * S = G) (hS : IsUnit S) (hD : R * G = 1) (v : X) :
    ‖v‖^2 ≤ ‖LinearMap.toContinuousLinearMap R‖ * ‖S v‖^2 := by
  have h : S * R * S = 1 := by
    have hv : R * S * S = 1 := by rw [mul_assoc,hsg,hD]
    exact hS.mul_right_cancel (by rw [mul_assoc S R, mul_assoc S (R * S), hv, mul_one, one_mul])
  have he : inner ℝ (R (S v)) (S v) = ‖v‖^2 := by
    have hv : S (R (S v)) = v := LinearMap.congr_fun h v
    rw [← hs,hv,real_inner_self_eq_norm_sq]
  rw [← he]
  refine (real_inner_le_norm _ _).trans ?_
  rw [sq,← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((LinearMap.toContinuousLinearMap R).le_opNorm _) (norm_nonneg _)

theorem moving_matrix_sharp (hg : G.IsSymmetric)
    (hgp : ∀ x, x ≠ 0 → 0 < inner ℝ (G x) x)
    (hh : H.IsSymmetric) (hhp : ∀ x, x ≠ 0 → 0 < inner ℝ (H x) x)
    (hd : LinearMap.det H = LinearMap.det G) :
    let D := Ring.inverse G
    let C := ‖LinearMap.toContinuousLinearMap D‖
    let N := D * H
    let n : ℝ := Module.finrank ℝ X
    let e := LinearMap.trace ℝ X N - n
    0 ≤ e ∧ LinearMap.trace ℝ X N ≤ C * LinearMap.trace ℝ X H ∧
    LinearMap.trace ℝ X (LinearMap.adjoint (N-1) * (N-1)) ≤
      e * (C * LinearMap.trace ℝ X H + n - 2) ∧
    e * (C * LinearMap.trace ℝ X H + n - 2) ≤ 2*C*e*LinearMap.trace ℝ X H := by
  intro D C N n e
  obtain ⟨S,hs,hp,hsg,hS⟩ := positive_root hg hgp
  obtain ⟨R,hsr⟩ := hS.exists_right_inv
  have hrs : R * S = 1 := hS.mul_left_cancel (by rw [← mul_assoc,hsr,one_mul,mul_one])
  have hr := inverse_symmetric hs hsr
  have hG : IsUnit G := hsg ▸ hS.mul hS
  have hD : D * G = 1 := Ring.inverse_mul_cancel G hG
  have hD' : S * D = R := hS.mul_left_cancel (by
    rw [← mul_assoc,hsg,hsr]
    exact Ring.mul_inverse_cancel G hG)
  let A := S * N * R
  have he : A = R * H * R := by unfold A N; rw [← mul_assoc S,hD']
  have hA : A.IsSymmetric := by
    intro x y
    rw [he]
    change inner ℝ (R (H (R x))) y = inner ℝ x (R (H (R y)))
    rw [hr,hh,hr]
  have ha (x : X) (hx : x ≠ 0) : 0 < inner ℝ (A x) x := by
    have hx' : R x ≠ 0 := by
      intro hz
      have hv : S (R x) = x := LinearMap.congr_fun hsr x
      exact hx (by rw [← hv,hz,map_zero])
    rw [he,Module.End.mul_apply,Module.End.mul_apply,hr]
    exact hhp _ hx'
  have hdet : LinearMap.det A = 1 := by
    unfold A N
    rw [conjugate_det hrs,map_mul,hd,← map_mul,hD,map_one]
  have h₁ : S * N = A * S := by unfold A; rw [mul_assoc,hrs,mul_one]
  have h₂ : S * S * N = H := by
    unfold N
    rw [hsg,← mul_assoc,show G * D = 1 from Ring.mul_inverse_cancel G hG,one_mul]
  have h := metric_frame_sum hs hp h₁ h₂ (inverse_square_coercive hs hsg hS hD) hA ha hdet
  dsimp only at h
  rw [show LinearMap.trace ℝ X A = LinearMap.trace ℝ X N from trace_change hrs N] at h
  exact h

end Crossing.MetricOT
end
