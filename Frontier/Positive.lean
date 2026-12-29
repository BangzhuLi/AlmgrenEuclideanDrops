module

public import OAI.Analysis.BiholderTransport.Contact.Subgradient
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

/-! Convexity determines the sign of the quadratic part at an Alexandrov point. -/
open Set OAI.WeakMTWTransport

namespace Crossing.Alex
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A centered second difference eliminates the linear part. No continuity of the
derivative near the expansion point or symmetry of the operator is required. -/
theorem quadratic_nonneg {f : E → ℝ} {x p : E} {A : E →L[ℝ] E}
    (hc : ConvexOn ℝ univ f)
    (hexp : HasQuadraticExpansion (fun h => f (x + h)) p A) :
    ∀ v : E, 0 ≤ inner ℝ v (A v) := by
  have hmid (h : E) : 2 * f x ≤ f (x + h) + f (x + -h) := by
    have he : (1/2 : ℝ) • (x + h) + (1/2 : ℝ) • (x + -h) = x := by
      rw [← smul_add, add_add_add_comm, add_neg_cancel, add_zero, smul_add, ← add_smul]
      norm_num
    have hm := hc.2 (mem_univ (x + h)) (mem_univ (x + -h))
      (show (0 : ℝ) ≤ 1/2 by norm_num) (show (0 : ℝ) ≤ 1/2 by norm_num) (by norm_num)
    rw [he, smul_eq_mul, smul_eq_mul] at hm
    linarith only [hm]
  intro v
  by_contra ha
  have hneg : inner ℝ v (A v) < 0 := lt_of_not_ge ha
  let ε : ℝ := -inner ℝ v (A v) / (4 * (‖v‖ ^ 2 + 1))
  have hε : 0 < ε := div_pos (neg_pos.mpr hneg) (by positivity)
  have hεeq : ε * (4 * (‖v‖ ^ 2 + 1)) = -inner ℝ v (A v) :=
    div_mul_cancel₀ _ (by positivity)
  have hsmall : inner ℝ v (A v) + 2 * ε * ‖v‖ ^ 2 < 0 := by
    linarith only [hneg, hε, hεeq]
  obtain ⟨d, hd, hrem⟩ := hexp ε hε
  let t : ℝ := d / (‖v‖ + 1)
  have ht : 0 < t := div_pos hd (by positivity)
  have hteq : t * (‖v‖ + 1) = d := div_mul_cancel₀ _ (by positivity)
  have hn : ‖t • v‖ < d := by
    rw [norm_smul_of_nonneg ht.le]
    linarith only [ht, hteq]
  have hp := (abs_le.mp (hrem (t • v) hn)).2
  have hm := (abs_le.mp (hrem (-(t • v)) (by rwa [norm_neg]))).2
  simp only [quadraticTaylor, add_zero, norm_neg, map_neg, inner_neg_left,
    inner_neg_right, neg_neg] at hp hm
  have hsum : 0 ≤ inner ℝ (A (t • v)) (t • v) + 2 * ε * ‖t • v‖ ^ 2 := by
    linarith only [hmid (t • v), hp, hm]
  have hsym : inner ℝ (A v) v = inner ℝ v (A v) := real_inner_comm _ _
  rw [map_smul, real_inner_smul_left, real_inner_smul_right, hsym,
    norm_smul_of_nonneg ht.le] at hsum
  have hbad := mul_neg_of_pos_of_neg (pow_pos ht 2) hsmall
  linarith only [hsum, hbad]

end Crossing.Alex
