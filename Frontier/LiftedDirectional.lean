module

public import Frontier.LiftedJet

@[expose] public section

/-! The one-sided cone estimate at the base point suffices, by
testing the opposite direction. The derivative retains the extra
factor of the vertical coordinate in the radial direction. -/
open Set Filter Metric MeasureTheory LiMath.Analysis
open scoped Topology NNReal ENNReal
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian Crossing.Alex
variable {n : ℕ} {K : Set (Model.X n)} {u : Model.X n → Model.X n}
  {M r δ c : ℝ} {x y z e : Model.X n}

variable {A : ℝ} {F : Model.X n → ℝ}

theorem lifted_directional_lower (hA : 0 ≤ A)
    (hl : ∀ q v, F q - F v ≤ 4*A*reciprocalW q*liftedDist q v)
    (hd : DifferentiableAt ℝ F x) (v : Model.X n) :
    -(fderiv ℝ F x v) ≤ 8*A*(reciprocalW x)^2 *
      Real.sqrt (‖v‖^2 - inner ℝ (normal x) v ^ 2) := by
  let a := fun t : ℝ => x + t • v
  have he : a 0 = x := by simp [a]
  have ha : HasDerivAt a v 0 := by
    simpa only [one_smul,a] using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x
  have ht {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {g : Model.X n → Y}
      (hg : DifferentiableAt ℝ g x) :
      Tendsto (fun t : ℝ => t⁻¹ • (g (a t) - g x)) (𝓝[>] 0) (𝓝 (fderiv ℝ g x v)) := by
    have h : HasDerivAt (g ∘ a) (fderiv ℝ g x v) 0 :=
      hg.hasFDerivAt.comp_hasDerivAt_of_eq 0 ha he.symm
    simpa only [Function.comp_apply,zero_add,he] using h.tendsto_slope_zero_right
  have ht₁ := (ht (normal_deriv x).differentiableAt).norm
  have ht₂ := (ht (reciprocalW_deriv x).differentiableAt).norm
  have ht₃ := (ht hd).neg
  have hρ := reciprocalW_pos x
  have hlim : -(fderiv ℝ F x v) ≤ 4*A*reciprocalW x *
      (‖fderiv ℝ normal x v‖ + ‖fderiv ℝ reciprocalW x v‖) := by
    apply le_of_tendsto_of_tendsto ht₃ ((ht₁.add ht₂).const_mul _)
    filter_upwards [self_mem_nhdsWithin] with t (ht' : 0 < t)
    simp only [smul_eq_mul,norm_smul,Real.norm_of_nonneg
      (inv_pos.mpr ht').le,Real.norm_eq_abs,abs_mul,abs_of_pos (inv_pos.mpr ht')]
    have h := mul_le_mul_of_nonneg_left (hl x (a t)) (inv_pos.mpr ht').le
    rw [liftedDist_comm,liftedDist] at h
    linarith only [h]
  refine hlim.trans ?_
  exact (mul_le_mul_of_nonneg_left (lifted_jet x v)
    (show 0 ≤ 4*A*reciprocalW x by positivity)).trans_eq (by ring)

theorem lifted_directional (hA : 0 ≤ A)
    (hl : ∀ q v, F q - F v ≤ 4*A*reciprocalW q*liftedDist q v)
    (hd : DifferentiableAt ℝ F x) (v : Model.X n) :
    |fderiv ℝ F x v| ≤ 8*A*(reciprocalW x)^2 *
      Real.sqrt (‖v‖^2 - inner ℝ (normal x) v ^ 2) := by
  rw [abs_le]
  have hn := lifted_directional_lower hA hl hd (-v)
  rw [map_neg,neg_neg,norm_neg,inner_neg_right,neg_sq] at hn
  exact ⟨neg_le.mp (lifted_directional_lower hA hl hd v),hn⟩

end Crossing.Contact
end
