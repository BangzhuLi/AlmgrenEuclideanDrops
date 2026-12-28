import Frontier.OriginalLayerFlux

/-! Uniform bound on each mollified weighted layer test,
independent of its smoothing radius. -/
open Set Filter Metric MeasureTheory LiMath.Analysis
open scoped Topology ContDiff NNReal ENNReal
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian Crossing.Alex Crossing.MetricOT
variable {n : ℕ} {K E : Set (Model.X n)} {u p : Model.X n → Model.X n}
  {φ Φ ψ β J τ σ g : Model.X n → ℝ} {H U : Model.X n → Model.X n →L[ℝ] Model.X n}
  {L R L₀ : ℝ≥0} {A B C a δ c : ℝ} {x y z t : Model.X n}

variable {s : Model.X n → ℝ}

theorem originalLayerFlux_test (ht : ContDiff ℝ 1 τ) (hs : ContDiff ℝ 1 s)
    (hτ : ∀ y, |τ y| ≤ A) (hd : ∀ y, ‖fderiv ℝ τ y‖ ≤ A)
    (h₀ : ∀ z, |s z| ≤ A * (1-‖normal z‖^2))
    (h₁ : ∀ z (Q : Model.X n →L[ℝ] Model.X n), Q.toLinearMap.IsSymmetric →
      (∀ v, 0 ≤ inner ℝ (Q v) v) →
      |fderiv ℝ s z (Q (normal z))| ≤ A * inverseCost z Q) :
    FluxTest (originalLayerFlux τ s) (8*A^2) (4*A^2) (8*A^2) := by
  have hA := (abs_nonneg _).trans (hτ 0)
  have hw (z y) : |τ y - s z| ≤ 2*A := by
    have h := (h₀ z).trans (mul_le_of_le_one_right hA
      (by linarith only [sq_nonneg ‖normal z‖]))
    exact (abs_sub _ _).trans (by linarith only [hτ y,h])
  have hzero (z : Model.X n) : inverseCost z 0 = 0 := by
    simp [inverseCost]
  refine ⟨originalLayerFlux_smooth ht hs,?_,?_,?_⟩
  · rintro ⟨z,y⟩
    have h := (layer_budget_gap ⟨norm_nonneg _,(norm_normal_lt_one z).le⟩
      (hτ y) (h₀ z) le_rfl).1
    change ‖(τ y - s z)^2 • normal z‖ ≤ _
    rw [norm_smul,Real.norm_of_nonneg (sq_nonneg _)]
    exact (mul_le_of_le_one_right (sq_nonneg _) (norm_normal_lt_one _).le).trans h
  · intro z y
    rw [originalLayerFlux_trace ht hs,layerFluxDensity,hzero,mul_zero,zero_add,
      zero_apply,map_zero,sub_zero,abs_mul,abs_mul,
      abs_of_pos (show (0:ℝ)<2 by norm_num)]
    have hb : |fderiv ℝ τ y (normal z)| ≤ A := by
      rw [← Real.norm_eq_abs]
      exact ((fderiv ℝ τ y).le_opNorm _).trans
        ((mul_le_of_le_one_right (norm_nonneg _) (norm_normal_lt_one _).le).trans (hd _))
    exact (mul_le_mul (mul_le_mul_of_nonneg_left (hw z y) (by norm_num : (0:ℝ) ≤ 2))
      hb (abs_nonneg _) (by positivity)).trans_eq (by ring)
  intro z y Q hsym hp
  have hc := inverse_cost_positive (q := z) hsym hp
  have he : slopeTrace (originalLayerFlux τ s) z y Q =
      (τ y - s z)^2 * inverseCost z Q -
      2*(τ y - s z)*fderiv ℝ s z (Q (normal z)) := by
    rw [eq_sub_of_add_eq (fluxTrace_split (originalLayerFlux τ s) z y Q).symm,
      originalLayerFlux_trace ht hs,originalLayerFlux_trace ht hs]
    simp only [layerFluxDensity,hzero,zero_apply,map_zero]
    ring
  rw [he]
  have h2 := pow_le_pow_left₀ (abs_nonneg _) (hw z y) 2
  rw [sq_abs] at h2
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg (mul_nonneg (sq_nonneg _) hc),abs_mul,abs_mul,
    abs_of_pos (show (0:ℝ)<2 by norm_num)]
  exact (add_le_add (mul_le_mul_of_nonneg_right h2 hc)
    (mul_le_mul (mul_le_mul_of_nonneg_left (hw z y) (by norm_num : (0:ℝ) ≤ 2))
      (h₁ z Q hsym hp) (abs_nonneg _) (by positivity))).trans_eq (by ring)

end Crossing.Contact
end
