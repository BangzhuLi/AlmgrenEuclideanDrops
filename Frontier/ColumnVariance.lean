import Frontier.PairwiseExcess
import Frontier.MovingFrame

/-! Exact column variance. Rebalance only the two extreme eigenvalues
while preserving the determinant, then apply AM–GM. -/
open Finset
noncomputable section
namespace Crossing.MetricOT
variable {ι : Type*} [Fintype ι]
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {A : Module.End ℝ X} {w : ι → ℝ}

theorem spectrum_quadratic_interval (b : OrthonormalBasis ι ℝ X)
    (hA : A.IsSymmetric) (he : ∀ i, A (b i) = w i • b i)
    {m M : ℝ} (hm : ∀ i, m ≤ w i) (hM : ∀ i, w i ≤ M) (x : X) :
    ‖A x‖^2 ≤ (m+M)*inner ℝ (A x) x - m*M*‖x‖^2 := by
  have ha (i : ι) : inner ℝ (A x) (b i) = w i * inner ℝ (b i) x := by
    rw [hA,he,real_inner_smul_right,real_inner_comm x (b i)]
  rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,
    ← b.sum_inner_mul_inner (A x) (A x),← b.sum_inner_mul_inner (A x) x,
    ← b.sum_inner_mul_inner x x,mul_sum,mul_sum,← sum_sub_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [real_inner_comm (A x) (b i),ha,real_inner_comm (b i) x]
  linarith only [mul_nonneg (mul_nonneg (sub_nonneg.mpr (hm i)) (sub_nonneg.mpr (hM i)))
    (sq_nonneg (inner ℝ (b i) x))]

theorem spectral_column_variance (b : OrthonormalBasis ι ℝ X)
    (hA : A.IsSymmetric) (he : ∀ i, A (b i) = w i • b i)
    (hw : ∀ i, 0 < w i) (hp : ∏ i, w i = 1)
    (i₀ : ι) {x : X} (hx : ‖x‖ = 1) (hu : 0 < inner ℝ (A x) x) :
    let u := inner ℝ (A x) x
    ‖A x - u • x‖^2 ≤ u * ((∑ k, w k) - Fintype.card ι) := by
  intro u
  obtain ⟨i,_,hi⟩ := exists_min_image univ w ⟨i₀,mem_univ i₀⟩
  obtain ⟨j,_,hj⟩ := exists_max_image univ w ⟨i₀,mem_univ i₀⟩
  have h := spectrum_quadratic_interval b hA he (fun k => hi k (mem_univ k))
    (fun k => hj k (mem_univ k)) x
  rw [hx,one_pow,mul_one] at h
  have hc : (w j-u)*(u-w i) ≤ u*((∑ k, w k) - Fintype.card ι) := by
    by_cases hij : i = j
    · subst j
      have ht := LiMath.Geometry.Transport27.trace_nonneg w (fun k => (hw k).le) hp.ge
      simp only [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one] at ht
      exact le_trans (by unfold u; nlinarith only [sq_nonneg (inner ℝ (A x) x-w i)]) (mul_nonneg hu.le ht)
    exact extreme_pair_gap w hw hp i j hij hu
  rw [norm_sub_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,
    abs_of_pos hu,hx]
  unfold u at *
  linarith only [h,hc]

end Crossing.MetricOT
end
