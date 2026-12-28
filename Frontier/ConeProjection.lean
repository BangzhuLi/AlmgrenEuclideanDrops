import Frontier.ChartHausdorff
import Frontier.ChartSurface

/-! Tangential projection of a set whose secants lie in a fixed cone.
The projected volume is the intrinsic volume of the tangent space. -/

open Set MeasureTheory MeasureTheory.Measure
open LiMath.Measure.FlatHausdorff
open scoped ENNReal NNReal

namespace Crossing.Contact

variable {n : ℕ} {v x y : Model.X n} {S T : Set (Model.X n)} {ε : ℝ}

/-- The actual chart coordinate is a contraction onto the tangent plane. -/
theorem chartCoordinate_nonexpanding (hv : ‖v‖ = 1) :
    LipschitzWith 1 (chartCoordinate hv) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm, dist_eq_norm, ← map_sub, NNReal.coe_one, one_mul]
  change ‖P v (x - y)‖ ≤ _
  exact le_of_sq_le_sq (P_contract_sq hv _) (norm_nonneg _)

/-- A conical bound on a secant prevents its projection from shrinking
by a factor smaller than the indicated square root. -/
theorem chartCoordinate_cone_lower (hv : ‖v‖ = 1)
    (he : 0 ≤ ε) (he' : ε < 1)
    (hc : |inner ℝ (x - y) v| ≤ ε * ‖x - y‖) :
    Real.sqrt (1 - ε ^ 2) * dist x y ≤ dist (chartCoordinate hv x) (chartCoordinate hv y) := by
  have hε : 0 < 1 - ε ^ 2 := by nlinarith
  have hi : inner ℝ (x - y) v ^ 2 ≤ (ε * ‖x - y‖) ^ 2 :=
    sq_le_sq.mpr (hc.trans (le_abs_self _))
  rw [dist_eq_norm, dist_eq_norm, ← map_sub]
  change Real.sqrt (1 - ε ^ 2) * ‖x - y‖ ≤ ‖P v (x - y)‖
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [mul_pow, Real.sq_sqrt hε.le, P_apply, norm_sub_sq_real (x - y) _,
    real_inner_smul_right,
    norm_smul, hv, mul_one, Real.norm_eq_abs, sq_abs]
  have hs : inner ℝ v (x - y) = inner ℝ (x - y) v := real_inner_comm _ _
  rw [hs]
  nlinarith only [hi]

/-- For every subset of a conical piece, the projected volume bounds
the calibrated Hausdorff measure from both sides. The tangent plane may
have dimension zero. No measurability or finite-mass hypothesis is used. -/
theorem cone_projection_volume_bounds (hv : ‖v‖ = 1) (he : 0 ≤ ε) (he' : ε < 1)
    (hc : ∀ x ∈ S, ∀ y ∈ S, |inner ℝ (x - y) v| ≤ ε * ‖x - y‖)
    (ht : T ⊆ S) :
    volume (chartCoordinate hv '' T) ≤
      ENNReal.ofReal (factor (n - 1)) * hausdorffMeasure ((n - 1 : ℕ) : ℝ) T ∧
    ENNReal.ofReal (factor (n - 1)) * hausdorffMeasure ((n - 1 : ℕ) : ℝ) T ≤
      (ENNReal.ofReal (Real.sqrt (1 - ε ^ 2))⁻¹) ^ (n - 1) * volume (chartCoordinate hv '' T) := by
  have ha : 0 < Real.sqrt (1 - ε ^ 2) := Real.sqrt_pos.mpr (by nlinarith)
  exact chart_volume_bounds (tangentSpace_dim hv) (chartCoordinate_nonexpanding hv).lipschitzOnWith
    ha (fun x hx y hy => chartCoordinate_cone_lower hv he he' (hc x hx y hy)) ht

end Crossing.Contact
