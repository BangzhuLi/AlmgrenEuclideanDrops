module

public import Frontier.RankFlux

@[expose] public section

/-! Bounds for the radial coefficient and the derivative of a variable
matrix field applied to the position vector. -/
open Set Filter Metric MeasureTheory MeasureTheory.Measure LiMath.Analysis
open scoped Topology ContDiff NNReal ENNReal
noncomputable section
namespace Crossing.Contact

variable {T : Type*} [NormedAddCommGroup T] [InnerProductSpace ℝ T] [FiniteDimensional ℝ T]
  {V : T → ℝ} {F : T → T} {A : T → T →L[ℝ] T} {x : T}
  {φ q : ℝ → ℝ} {R ε l B L M : ℝ}


theorem rank_axis_trace (hA : DifferentiableAt ℝ A x)
    (hd : ‖fderiv ℝ A x‖ ≤ M)
    (hu : ∀ w, inner ℝ (A x w) w ≤ ‖w‖^2) :
    traceDiv (fun a => A a a) x ≤ (Module.finrank ℝ T : ℝ) * (1+M*‖x‖) := by
  classical
  let e := stdOrthonormalBasis ℝ T
  have hdiff := hA.hasFDerivAt.clm_apply (hasFDerivAt_id (𝕜 := ℝ) x)
  simp only [id_eq] at hdiff
  have hdir (w : T) (hw : ‖w‖ = 1) :
      inner ℝ w (fderiv ℝ (fun a => A a a) x w) ≤ 1+M*‖x‖ := by
    rw [hdiff.fderiv]
    change inner ℝ w (A x w + fderiv ℝ A x w x) ≤ _
    rw [inner_add_right,real_inner_comm (A x w) w]
    apply add_le_add
    · simpa only [hw,one_pow] using hu w
    refine (real_inner_le_norm _ _).trans ?_
    rw [hw,one_mul]
    refine ((fderiv ℝ A x w).le_opNorm x).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    exact ((fderiv ℝ A x).le_opNorm w).trans (by rw [hw,mul_one]; exact hd)
  rw [traceDiv,LinearMap.trace_eq_matrix_trace ℝ e.toBasis]
  simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply,
    e.coe_toBasis, e.coe_toBasis_repr_apply, e.repr_apply_apply]
  have hb := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hdir (e i) (e.norm_eq_one i))
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hb
  exact hb

omit [FiniteDimensional ℝ T] in
theorem rank_axis_coeff (hx : 0 < ‖x‖)
    (hclose : ‖A x - ContinuousLinearMap.id ℝ T‖ ≤ M * ‖x‖)
    (hl : (1:ℝ)/8 * ‖x‖^2 ≤ inner ℝ (A x x) x) :
    let e := inner ℝ x (A x x) / ‖x‖^2
    (1:ℝ)/8 ≤ e ∧ 1-M*‖x‖ ≤ e := by
  intro e
  have h := ((A x - ContinuousLinearMap.id ℝ T).le_opNorm x).trans
    (mul_le_mul_of_nonneg_right hclose hx.le)
  rw [_root_.sub_apply,ContinuousLinearMap.id_apply,norm_sub_rev] at h
  have h₁ := (real_inner_le_norm (x - A x x) x).trans (mul_le_mul_of_nonneg_right h hx.le)
  rw [inner_sub_left,real_inner_self_eq_norm_sq] at h₁
  unfold e
  rw [real_inner_comm]
  exact ⟨(le_div_iff₀ (by positivity)).mpr hl,
    (le_div_iff₀ (by positivity)).mpr (by linarith only [h₁])⟩

theorem rankFlux_trace_bound (hx : 0 < ‖x‖)
    (hφ : HasDerivAt φ (-(‖x‖*q ‖x‖)) ‖x‖) (hq : HasDerivAt q l ‖x‖)
    (hφ' : 0 ≤ φ ‖x‖) (hq' : 0 ≤ q ‖x‖)
    (hV : DifferentiableAt ℝ V x) (hF : DifferentiableAt ℝ F x) (hA : DifferentiableAt ℝ A x)
    (hs : ∀ v w, inner ℝ (A x v) w = inner ℝ v (A x w))
    (hu : ∀ w, inner ℝ (A x w) w ≤ ‖w‖^2) (hd : ‖fderiv ℝ A x‖ ≤ M)
    (hv : 0 ≤ V x) (hf : traceDiv F x ≤ L * V x)
    (hb : ‖F x - A x (gradient V x)‖ ≤ B * V x) :
    let t := ‖x‖
    let d : ℝ := Module.finrank ℝ T
    let e := inner ℝ x (A x x) / t^2
    traceDiv (rankFlux A V F φ q) x ≤
      (L*φ t + B*t*q t + d*(1+M*t)*q t + t*l*e) * V x := by
  intro t d e
  have h₁ := mul_le_mul_of_nonneg_left hf hφ'
  have h₂ := mul_le_mul_of_nonneg_left (rank_axis_trace hA hd hu) (mul_nonneg hv hq')
  have h₃ := (abs_real_inner_le_norm x _).trans (mul_le_mul_of_nonneg_left hb hx.le)
  have h₄ := mul_le_mul_of_nonneg_left (abs_le.mp h₃).1 hq'
  have he : inner ℝ x (A x x) / ‖x‖ = ‖x‖ * e := by unfold e t; field_simp
  rw [rankFlux_trace hx hφ hq hV hF hA hs,he]
  unfold t d
  linarith only [h₁,h₂,h₄]

end Crossing.Contact
end
