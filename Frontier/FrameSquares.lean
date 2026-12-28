import Frontier.MovingFrame
import Frontier.PairwiseExcess

/-! Hilbert–Schmidt square computed in an arbitrary real orthonormal
basis, and its exact transformation under an eigenbasis. -/
open Finset
noncomputable section
namespace Crossing.MetricOT
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]

omit [FiniteDimensional ℝ X] in
theorem sum_form_trace (b : OrthonormalBasis ι ℝ X) (T : Module.End ℝ X) :
    ∑ i, inner ℝ (T (b i)) (b i) = LinearMap.trace ℝ X T := by
  classical
  rw [LinearMap.trace_eq_matrix_trace ℝ b.toBasis]
  simp only [Matrix.trace,Matrix.diag_apply,LinearMap.toMatrix_apply,
    b.coe_toBasis,b.coe_toBasis_repr_apply,b.repr_apply_apply]
  exact sum_congr rfl fun i _ => real_inner_comm _ _

theorem sum_sq_trace (b : OrthonormalBasis ι ℝ X) (T : Module.End ℝ X) :
    ∑ i, ‖T (b i)‖^2 = LinearMap.trace ℝ X (LinearMap.adjoint T * T) := by
  rw [← sum_form_trace b]
  exact sum_congr rfl fun i _ => by
    rw [Module.End.mul_apply,LinearMap.adjoint_inner_left,real_inner_self_eq_norm_sq]

theorem spectral_square_excess {A : Module.End ℝ X} {w : ι → ℝ}
    (b : OrthonormalBasis ι ℝ X) (e : OrthonormalBasis κ ℝ X)
    (he : ∀ i, A (b i) = w i • b i) (hw : ∀ i, 0 < w i) (hp : ∏ i, w i = 1) :
    ∑ j, ‖(A-1) (e j)‖^2 ≤ ((∑ i, w i) - Fintype.card ι) *
      ((∑ i, w i) + Fintype.card ι - 2) := by
  rw [sum_sq_trace,← sum_sq_trace b]
  refine le_trans (le_of_eq (sum_congr rfl ?_)) (pairwise_excess w hw hp)
  intro i _
  rw [LinearMap.sub_apply,Module.End.one_apply,he,show w i • b i - b i = (w i - 1) • b i by rw [sub_smul,one_smul],
    norm_smul,Real.norm_eq_abs,b.orthonormal.1,mul_one,sq_abs]

end Crossing.MetricOT
end
