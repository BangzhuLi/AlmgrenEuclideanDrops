import Frontier.ColumnVariance

/-! In an eigenvector of the metric square root the diagonal term
of the conjugated operator does not change. Only the orthogonal
variance is multiplied by the metric condition bound. -/
noncomputable section
namespace Crossing.MetricOT
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {S N A H : Module.End ℝ X} {C e s : ℝ} {x : X}

theorem column_norm_split {y : X} (hx : ‖x‖ = 1) {u : ℝ} (hu : inner ℝ y x = u) :
    ‖y - x‖^2 = ‖y - u • x‖^2 + (u-1)^2 := by
  rw [norm_sub_sq_real,norm_sub_sq_real,real_inner_smul_right,hu,norm_smul,
    Real.norm_eq_abs,hx,mul_one,sq_abs]
  ring

theorem metric_column_estimate (hs : S.IsSymmetric) (hsn : S * N = A * S)
    (hh : S * S * N = H) (hc : ∀ v, ‖v‖^2 ≤ C * ‖S v‖^2)
    (hx : ‖x‖ = 1) (hv : S x = s • x) (hpos : 0 < s)
    (hu : 0 < inner ℝ (A x) x)
    (hvar : ‖A x - inner ℝ (A x) x • x‖^2 ≤ inner ℝ (A x) x * e) :
    inner ℝ (A x) x ≤ C * inner ℝ (H x) x ∧
    ‖(N-1) x‖^2 ≤ ‖(A-1) x‖^2 + (C * inner ℝ (H x) x - inner ℝ (A x) x) * e := by
  let u := inner ℝ (A x) x
  have hnx : S (N x) = s • A x := by
    have h := LinearMap.congr_fun hsn x
    rwa [Module.End.mul_apply,Module.End.mul_apply,hv,map_smul] at h
  have hnu : inner ℝ (N x) x = u := by
    have h : inner ℝ (S (N x)) x = inner ℝ (N x) (S x) := hs _ _
    rw [hnx,hv,real_inner_smul_left,real_inner_smul_right] at h
    exact mul_left_cancel₀ hpos.ne' h.symm
  have hhx : inner ℝ (H x) x = s^2 * u := by
    rw [← hh,Module.End.mul_apply,Module.End.mul_apply,hs (S (N x)),hnx,hv,
      real_inner_smul_left,real_inner_smul_right]
    unfold u
    ring
  have hsc : 1 ≤ C * s^2 := by
    simpa only [hv,norm_smul,Real.norm_eq_abs,hx,mul_one,sq_abs,one_pow] using hc x
  have h1 : ‖N x - u • x‖^2 ≤ C * s^2 * ‖A x - u • x‖^2 := by
    have h := hc (N x - u • x)
    rw [map_sub,hnx,map_smul,hv,smul_comm u s,← smul_sub,norm_smul,
      Real.norm_eq_abs,mul_pow,sq_abs,← mul_assoc] at h
    exact h
  rw [hhx,LinearMap.sub_apply,LinearMap.sub_apply,Module.End.one_apply,
    column_norm_split hx hnu,column_norm_split hx (show inner ℝ (A x) x = u from rfl)]
  refine ⟨by rw [← mul_assoc]; exact le_mul_of_one_le_left hu.le hsc,?_⟩
  change ‖A x - u • x‖^2 ≤ u * e at hvar
  change _ ≤ _ + (C * (s ^ 2 * u) - u) * e
  linarith only [h1,mul_le_mul_of_nonneg_left hvar (sub_nonneg.mpr hsc)]

end Crossing.MetricOT
end
