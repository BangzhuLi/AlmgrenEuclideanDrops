module

public import Frontier.LayerScalar

@[expose] public section

/-! The regular density on paired points. Any translation can be absorbed
in τ and in the nonnegative distance r. -/
open Set Filter Metric MeasureTheory LiMath.Analysis
open scoped Topology ContDiff NNReal ENNReal
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian Crossing.Alex
variable {n : ℕ} {v z q : Model.X n} {A C s t : ℝ}
  {D : Model.X n →L[ℝ] ℝ} {U : Model.X n →L[ℝ] Model.X n}


open Crossing.MetricOT
variable {B a b j r : ℝ} {G : Model.X n →L[ℝ] Model.X n}
  {H : Module.End ℝ (Model.X n)} {τ : Model.X n → ℝ} {y : Model.X n}

theorem layer_flux_paired (hsp : SpectralPair G.toLinearMap H U.toLinearMap)
    (hex : InverseExcess G.toLinearMap H U.toLinearMap b j)
    (hG : G.toLinearMap.IsSymmetric) (hU : U.toLinearMap.IsSymmetric)
    (hp : ∀ v, 0 ≤ inner ℝ (G v) v) (hc : inverseCost q G ≤ C)
    (hb : 0 < b) (hj : 0 ≤ j) (ha : b⁻¹ ≤ a)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hr : 0 ≤ r)
    (hD : ∀ v, |D v| ≤ A * (reciprocalW q)^2 *
      Real.sqrt (‖v‖^2 - inner ℝ (normal q) v ^2))
    (ht : |τ y - s| ≤ B * min 1 r)
    (hd : |fderiv ℝ τ y (normal q) - D (G (normal q))| ≤ B * min 1 r) :
    |layerFluxDensity τ y q s D U| ≤ layerPairConstant A B C a * (min 1 (r^2) + j) := by
  obtain ⟨N,_,_,hgn,_,hj'⟩ := hex
  have he : LinearMap.trace ℝ (Model.X n) N - Module.finrank ℝ (Model.X n) ≤ a*j := by
    have h := (le_inv_mul_iff₀ hb).mpr hj'
    exact h.trans (mul_le_mul_of_nonneg_right ha hj)
  obtain ⟨he',hrel⟩ := hsp.relative_error hgn he
  have hm := relativeExcess_nonneg he'
  obtain ⟨h₁,h₂⟩ := layer_budget_relative hG hU hA hD (fun v => (hrel v).1)
  have hcost := inverse_cost_positive (q := q) hG hp
  have h' := mul_le_mul_of_nonneg_left hc hm
  have hhi : |inverseCost q U| ≤ C + C * relativeExcess (a*j) := by
    rw [abs_le]
    constructor <;> linarith only [(abs_le.mp h₁).1,(abs_le.mp h₁).2,hcost,hc,h']
  have hw : |fderiv ℝ τ y (normal q) - D (U (normal q))| ≤
      B * min 1 r + A*C*relativeExcess (a*j) := by
    have h₃ := abs_sub_le (fderiv ℝ τ y (normal q)) (D (G (normal q))) (D (U (normal q)))
    rw [abs_sub_comm (D (G (normal q)))] at h₃
    linarith only [h₃,h₂,hd,mul_le_mul_of_nonneg_left h' hA]
  have hr' : min 1 r ∈ Icc (0:ℝ) 1 := ⟨le_min zero_le_one hr,min_le_left _ _⟩
  have heq : min 1 (r^2) = (min 1 r)^2 := by
    rcases le_total r 1 with h|h
    · rw [min_eq_right h,min_eq_right (show r^2 ≤ 1 by nlinarith)]
    · rw [min_eq_left h,min_eq_left (show 1 ≤ r^2 by nlinarith),one_pow]
  rw [heq]
  exact layer_flux_scalar hA hB (hcost.trans hc) ((inv_pos.mpr hb).le.trans ha)
    hj hr' ht hhi hw

end Crossing.Contact
end
