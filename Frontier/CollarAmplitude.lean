module

public import Frontier.CollarLift

@[expose] public section

/-! The scaled inverse and its mollifications grow at most linearly
in W. The constants use one fixed inball and an enclosing ball. -/
open Set Filter Metric MeasureTheory LiMath.Analysis
open scoped Topology NNReal ENNReal
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian Crossing.Alex
variable {n : ℕ} {K E : Set (Model.X n)} {u p T S V q : Model.X n → Model.X n}
  {φ Φ ψ β J g : Model.X n → ℝ} {H U : Model.X n → Model.X n →L[ℝ] Model.X n}
  {B R L : ℝ≥0} {C M r b a δ c : ℝ} {x y z e : Model.X n}
  {D Q : Model.X n →L[ℝ] Model.X n}

def collarAmplitude (B : ℝ≥0) (r a : ℝ) :=
  (B:ℝ) + (B:ℝ) * (1 + r/(2*a)) + (1 + r/(2*a)) * r

theorem collar_amplitude (hk : Model.body K) (hr : K ⊆ closedBall 0 r)
    (hu : Supports (envelope K) u K) (ha : 0 < a) (hi : closedBall x a ⊆ K)
    (hS : LipschitzWith B S)
    (hT : ∀ y ∈ interior K, S (slope (envelope K) u δ y) =
      W (slope (envelope K) u δ y) • y)
    {Y : ℕ → Model.X n → Model.X n} (hY : LipSmoothing S B Y) (j : ℕ) (z : Model.X n) :
    ‖Y j z‖ ≤ collarAmplitude B r a * W z := by
  let v := slope (envelope K) u δ x
  have hx : x ∈ interior K := mem_interior_iff_mem_nhds.mpr
    (mem_of_superset (closedBall_mem_nhds x ha) hi)
  have hx' : ‖x‖ ≤ r := by simpa [mem_closedBall] using hr (interior_subset hx)
  have hr' := (norm_nonneg _).trans hx'
  have hv : ‖v‖ ≤ r/(2*a) := core_slope_inball hk hr hu _ ha hi
  have hW : W v ≤ 1 + r/(2*a) := by
    have h : W v ≤ 1 + ‖v‖ := by nlinarith only [W_sq v,W_pos v,norm_nonneg v]
    exact h.trans (add_le_add le_rfl hv)
  have hv' : ‖S v‖ ≤ (1+r/(2*a))*r := by
    rw [show S v = W v • x from hT x hx,norm_smul,Real.norm_of_nonneg (W_pos _).le]
    exact mul_le_mul hW hx' (norm_nonneg _) (by positivity)
  have hdist : dist z v ≤ W z + r/(2*a) := by
    rw [dist_eq_norm]
    exact (norm_sub_le _ _).trans (add_le_add (collar_W_norm _) hv)
  have h₁ := (hY.error j z).trans (div_le_self B.coe_nonneg (by simp))
  have h₂ := (hS.dist_le_mul z v).trans (mul_le_mul_of_nonneg_left hdist B.coe_nonneg)
  have h₃ : ‖Y j z‖ ≤ B + ((B:ℝ) * (W z + r/(2*a)) + (1+r/(2*a))*r) := by
    rw [← dist_zero_right (S v)] at hv'
    rw [← dist_zero_right]
    exact (dist_triangle _ (S z) _).trans
      (add_le_add h₁ ((dist_triangle _ (S v) _).trans (add_le_add h₂ hv')))
  refine h₃.trans ?_
  have h₄ : 0 ≤ (B:ℝ)*(1+r/(2*a)) + (1+r/(2*a))*r := by positivity
  unfold collarAmplitude
  linarith only [mul_le_mul_of_nonneg_left (collar_W_one z) h₄]

end Crossing.Contact
end
