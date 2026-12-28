import Frontier.MetricColumn
import Frontier.FrameSquares

/-! Sum the sharp column bound in a metric eigenbasis. The two
Hilbert–Schmidt norms are independent of this intermediate basis. -/
open Finset
noncomputable section
namespace Crossing.MetricOT
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] {S N A H : Module.End ℝ X} {C : ℝ}

theorem metric_frame_sum (hs : S.IsSymmetric)
    (hp : ∀ x, x ≠ 0 → 0 < inner ℝ (S x) x)
    (hsn : S * N = A * S) (hh : S * S * N = H)
    (hc : ∀ v, ‖v‖^2 ≤ C * ‖S v‖^2)
    (hA : A.IsSymmetric) (ha : ∀ x, x ≠ 0 → 0 < inner ℝ (A x) x)
    (hd : LinearMap.det A = 1) :
    let n : ℝ := Module.finrank ℝ X
    let e := LinearMap.trace ℝ X A - n
    0 ≤ e ∧ LinearMap.trace ℝ X A ≤ C * LinearMap.trace ℝ X H ∧
    LinearMap.trace ℝ X (LinearMap.adjoint (N-1) * (N-1)) ≤
      e * (C * LinearMap.trace ℝ X H + n - 2) ∧
    e * (C * LinearMap.trace ℝ X H + n - 2) ≤ 2*C*e*LinearMap.trace ℝ X H := by
  intro n e
  obtain ⟨b,w,he,hw,hprod⟩ := eigen_data hA (by
    intro x
    by_cases hx : x = 0
    · simp [hx]
    exact (ha x hx).le) hd
  let B := hs.eigenvectorBasis rfl
  let s := hs.eigenvalues rfl
  have hB (i) : S (B i) = s i • B i := hs.apply_eigenvectorBasis rfl i
  have htr : (∑ i, w i) = LinearMap.trace ℝ X A := by
    rw [← sum_form_trace b]
    simp only [he,real_inner_smul_left,b.inner_eq_one,mul_one]
  have hcard : (Fintype.card (Fin (Module.finrank ℝ X)) : ℝ) = n := by
    rw [Fintype.card_fin]
  have he₀ : 0 ≤ e := by
    have h := LiMath.Geometry.Transport27.trace_nonneg w (fun k => (hw k).le) hprod.ge
    rwa [sum_sub_distrib,htr,sum_const,card_univ,nsmul_eq_mul,mul_one,hcard] at h
  have hcol (i : Fin (Module.finrank ℝ X)) :
      inner ℝ (A (B i)) (B i) ≤ C * inner ℝ (H (B i)) (B i) ∧
      ‖(N-1) (B i)‖^2 ≤ ‖(A-1) (B i)‖^2 +
        (C * inner ℝ (H (B i)) (B i) - inner ℝ (A (B i)) (B i)) * e := by
    have hsi : 0 < s i := by
      have h := hp (B i) (B.orthonormal.ne_zero i)
      rwa [hB,real_inner_smul_left,B.inner_eq_one,mul_one] at h
    have hu := ha (B i) (B.orthonormal.ne_zero i)
    have ht := spectral_column_variance b hA he hw hprod i (B.orthonormal.1 i) hu
    rw [htr,hcard] at ht
    exact metric_column_estimate hs hsn hh hc (B.orthonormal.1 i) (hB i) hsi hu ht
  have htr' := sum_le_sum (s := univ) fun i _ => (hcol i).1
  rw [sum_form_trace,← mul_sum,sum_form_trace] at htr'
  refine ⟨he₀,htr',?_,?_⟩
  · have h := sum_le_sum (s := univ) fun i _ => (hcol i).2
    rw [sum_add_distrib,← sum_mul,sum_sub_distrib,← mul_sum,sum_form_trace,
      sum_form_trace,sum_sq_trace] at h
    have hsym := spectral_square_excess b B he hw hprod
    rw [htr,hcard] at hsym
    refine h.trans ((add_le_add_left hsym _).trans_eq ?_)
    unfold e
    ring
  have h : n ≤ C * LinearMap.trace ℝ X H := le_trans (sub_nonneg.mp he₀) htr'
  linarith only [he₀,mul_le_mul_of_nonneg_left h he₀]

end Crossing.MetricOT
end
