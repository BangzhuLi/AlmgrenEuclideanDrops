module

public import Frontier.CollarRelative

@[expose] public section

/-! Collar derivative error for the same inverse matrix that occurs
in the transport defect. No assumption of commuting Hessians. -/
open Set Filter Metric MeasureTheory LiMath.Analysis
open scoped Topology NNReal ENNReal
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian Crossing.Alex
variable {n : ℕ} {K E : Set (Model.X n)} {u p T S V q : Model.X n → Model.X n}
  {φ Φ ψ β J g : Model.X n → ℝ} {H U : Model.X n → Model.X n →L[ℝ] Model.X n}
  {B R L : ℝ≥0} {C M r b a δ c : ℝ} {x y z e : Model.X n}
  {D Q : Model.X n →L[ℝ] Model.X n}

open Crossing.MetricOT
variable {G : Model.X n →L[ℝ] Model.X n} {N A : Module.End ℝ (Model.X n)}
  {j t d : ℝ}

theorem collar_relative_move (hs : G.toLinearMap.IsSymmetric) (hu : ∀ v, 0 ≤ inner ℝ (G v) v)
    (hc : inverseCost z G ≤ C) (ht : 0 ≤ t)
    (hr : 0 ≤ r) (hcoer : ∀ v, ‖v‖^2 ≤ r * inner ℝ (G v) v)
    (h : ∀ v, inner ℝ (G (N v - v)) (N v - v) ≤ t ^ 2 * inner ℝ (G v) v) :
    ‖collarField z - N (collarField z)‖ ≤ Real.sqrt (r*C) * t := by
  have hq : reciprocalW z^3 * inner ℝ (G (normal z)) (normal z) ≤ C :=
    (mul_le_mul_of_nonneg_left ((real_inner_le_norm _ _).trans
      (mul_le_of_le_one_right (norm_nonneg _) (norm_normal_lt_one _).le))
      (pow_nonneg (reciprocalW_pos z).le 3)).trans
      ((collar_hessian_le_cost hs hu z (norm_normal_lt_one z).le).trans hc)
  have hC := (inverse_cost_positive hs hu).trans hc
  have hz : reciprocalW z ^4 ≤ reciprocalW z ^3 := by
    rw [pow_succ]
    exact mul_le_of_le_one_right (pow_nonneg (reciprocalW_pos _).le 3) (reciprocalW_le_one _)
  have hq' := (mul_le_mul_of_nonneg_right hz (hu (normal z))).trans hq
  have hN := (hcoer (N (normal z)-normal z)).trans (mul_le_mul_of_nonneg_left (h (normal z)) hr)
  rw [collarField_normal,_root_.map_smul,← smul_sub,norm_smul,Real.norm_eq_abs,abs_neg,
    abs_of_nonneg (sq_nonneg _),norm_sub_rev]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,Real.sq_sqrt (mul_nonneg hr hC)]
  refine (mul_le_mul_of_nonneg_left hN (sq_nonneg _)).trans ?_
  linarith only [mul_le_mul_of_nonneg_left hq' (mul_nonneg hr (sq_nonneg t))]

theorem collar_pair_error (hsp : SpectralPair G.toLinearMap A Q.toLinearMap)
    (hex : InverseExcess G.toLinearMap A Q.toLinearMap b j)
    (hD : D.toLinearMap * G.toLinearMap = 1)
    (hs : G.toLinearMap.IsSymmetric) (hu : ∀ v, 0 ≤ inner ℝ (G v) v)
    (hc : inverseCost z G ≤ C) (hr : 0 ≤ r)
    (hcoer : ∀ v, ‖v‖^2 ≤ r * inner ℝ (G v) v)
    (hb : 0 < b) (hj : 0 ≤ j) (ha : b⁻¹ ≤ a) :
    let t := relativeExcess (a*j)
    |collarTrace z Q - collarTrace z G| ≤ 4 * C * t ∧
    ‖collarField z - D (Q (collarField z))‖ ≤ Real.sqrt (r*C) * t := by
  intro t
  obtain ⟨N,_,_,hgn,_,hj'⟩ := hex
  have he : LinearMap.trace ℝ (Model.X n) N - Module.finrank ℝ (Model.X n) ≤ a*j := by
    have h := (le_inv_mul_iff₀ hb).mpr hj'
    exact h.trans (mul_le_mul_of_nonneg_right ha hj)
  have hN : D.toLinearMap * Q.toLinearMap = N := by
    rw [← hgn,← mul_assoc,hD,one_mul]
  obtain ⟨he',hrel⟩ := hsp.relative_error hgn he
  have ht := relativeExcess_nonneg he'
  constructor
  · exact collar_relative_trace hs hu hc ht (fun v => (hrel v).1)
  change ‖collarField z - (D.toLinearMap * Q.toLinearMap) (collarField z)‖ ≤ _
  rw [hN]
  exact collar_relative_move hs hu hc ht hr hcoer (fun v => (hrel v).2)


end Crossing.Contact
end
