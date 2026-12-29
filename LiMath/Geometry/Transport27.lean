module

public import LiMath.Aggregation
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Determinant-one spectral dissipation

After conjugating the regular transport derivative to a positive definite
symmetric matrix, choose its orthonormal eigenbasis. The entries of `t`
are its eigenvalues. The entries of `d` are the diagonal of the positive
semidefinite residual stress in that basis, without any commutation
assumption. The reduction to these scalar data is external to this file.
-/

namespace LiMath.Geometry.Transport27
open Finset
noncomputable section
set_option autoImplicit false

variable {ι : Type*} [Fintype ι]

/-- AM–GM in trace form, including the empty family. -/
theorem trace_nonneg (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i) (hp : 1 ≤ ∏ i, f i) :
    0 ≤ ∑ i, (f i - 1) := by
  by_contra! h
  let F : Option ι → ℝ := fun i => Option.elim i (1 - ∑ j, (f j - 1)) f
  have hF : ∀ i ∈ (univ : Finset (Option ι)), 0 ≤ F i := by
    intro i _
    cases i with
    | none => change 0 ≤ 1 - ∑ j, (f j - 1); linarith
    | some i => exact hf i
  have hs : ∑ i, F i ≤ (univ : Finset (Option ι)).card := by
    rw [Fintype.sum_option, card_univ, Fintype.card_option]
    change (1 - ∑ j, (f j - 1)) + ∑ i, f i ≤ _
    simp only [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one,
      Nat.cast_add, Nat.cast_one]
    linarith
  have H := LiMath.Aggregation.normalized_amgm univ F hF hs
  rw [Fintype.prod_option] at H
  change (1 - ∑ j, (f j - 1)) * ∏ i, f i ≤ 1 at H
  linarith [mul_pos (neg_pos.mpr h) (show 0 < ∏ i, f i by linarith)]

/-- A rational minorant of the squared distance of the square root from one. -/
def defect (x : ℝ) : ℝ := (x - 1)^2 / (2 * (1 + x))

/-- Positivity with its exact zero set on the nonnegative half-line. -/
theorem defect_sign (x : ℝ) (hx : 0 ≤ x) :
    0 ≤ defect x ∧ (defect x = 0 ↔ x = 1) := by
  have hp : 0 < 2 * (1 + x) := by linarith
  unfold defect
  exact ⟨div_nonneg (sq_nonneg _) hp.le, by
    rw [div_eq_zero_iff, sq_eq_zero_iff, sub_eq_zero]
    simp [hp.ne']⟩

/-- A rational, dimension-free quantitative trace bound. -/
theorem trace_defect (t : ι → ℝ) (ht : ∀ i, 0 ≤ t i) (hp : 1 ≤ ∏ i, t i) :
    ∑ i, defect (t i) ≤ ∑ i, (t i - 1) := by
  let f : ι → ℝ := fun i => (1 + t i - defect (t i)) / 2
  have hf : ∀ i, 0 ≤ f i := by
    intro i
    have hi : 0 < 1 + t i := by linarith [ht i]
    have he : f i = ((1 + t i)^2 + 4 * t i) / (4 * (1 + t i)) := by
      unfold f defect
      field_simp
      ring
    rw [he]
    exact div_nonneg (by linarith [sq_nonneg (1 + t i), ht i]) (by linarith)
  have hs : ∀ i, t i ≤ (f i)^2 := by
    intro i
    have hi : 0 < 1 + t i := by linarith [ht i]
    have he : (f i)^2 - t i = (defect (t i) / 2)^2 := by
      unfold f defect
      field_simp
      ring
    exact sub_nonneg.mp (he.symm ▸ sq_nonneg _)
  have hsq := hp.trans (LiMath.Aggregation.prod_mono_real univ
      (g := fun i => (f i)^2) (fun i _ => ht i) (fun i _ => hs i))
  rw [prod_pow] at hsq
  have h0 := LiMath.Aggregation.prod_nonneg_real univ f (fun i _ => hf i)
  have h1 : 1 ≤ ∏ i, f i := by
    by_contra! h
    linarith [mul_pos (sub_pos.mpr h) (show 0 < 1 + ∏ i, f i by linarith)]
  have aux : ∑ i, (t i - 1) - ∑ i, defect (t i) = 2 * ∑ i, (f i - 1) := by
    rw [← sum_sub_distrib, mul_sum]
    apply sum_congr rfl
    intro i _
    unfold f
    ring
  linarith [trace_nonneg f hf h1]

/-- Scalar form of the two directed traces in the regular loss. -/
def dissipation (d t : ι → ℝ) (b γ : ℝ) : ℝ :=
  ∑ i, ((b + d i) * ((t i)⁻¹ - 1) + (γ + d i) * (t i - 1))

/-- Exact splitting needs no determinant constraint or sign of the stress. -/
theorem decompose (d t : ι → ℝ) (b γ : ℝ) (ht : ∀ i, 0 < t i) :
    dissipation d t b γ =
      ∑ i, d i * (t i - 1)^2 / t i +
        b * ∑ i, ((t i)⁻¹ - 1) + γ * ∑ i, (t i - 1) := by
  unfold dissipation
  rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  have hi := ht i
  field_simp
  ring

/-- Quantitative bound in both directions, retaining the full residual stress. -/
theorem lower (d t : ι → ℝ) (b γ : ℝ) (ht : ∀ i, 0 < t i)
    (hp : ∏ i, t i = 1) (hb : 0 ≤ b) (hγ : 0 ≤ γ) :
    ∑ i, d i * (t i - 1)^2 / t i +
      b * ∑ i, defect ((t i)⁻¹) + γ * ∑ i, defect (t i) ≤ dissipation d t b γ := by
  have hpi : 1 ≤ ∏ i, (t i)⁻¹ := by rw [prod_inv_distrib, hp, inv_one]
  rw [decompose d t b γ ht]
  exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (trace_defect (fun i => (t i)⁻¹) (fun i => inv_nonneg.mpr (ht i).le) hpi) hb))
    (mul_le_mul_of_nonneg_left (trace_defect t (fun i => (ht i).le) hp.ge) hγ)

/-- Rigidity does not require a positive forward coefficient. -/
theorem zero_iff (d t : ι → ℝ) (b γ : ℝ) (ht : ∀ i, 0 < t i)
    (hp : ∏ i, t i = 1) (hd : ∀ i, 0 ≤ d i) (hb : 0 < b) (hγ : 0 ≤ γ) :
    dissipation d t b γ = 0 ↔ ∀ i, t i = 1 := by
  constructor
  · intro h
    have hn : 0 ≤ ∑ i, d i * (t i - 1)^2 / t i :=
      sum_nonneg fun i _ => div_nonneg (mul_nonneg (hd i) (sq_nonneg _)) (ht i).le
    have hf : 0 ≤ γ * ∑ i, defect (t i) :=
      mul_nonneg hγ (sum_nonneg fun i _ => (defect_sign _ (ht i).le).1)
    have hi (i : ι) := defect_sign _ (inv_nonneg.mpr (ht i).le)
    have hv : 0 ≤ ∑ i, defect ((t i)⁻¹) := sum_nonneg fun i _ => (hi i).1
    have hz : ∑ i, defect ((t i)⁻¹) = 0 := by
      rcases hv.eq_or_lt with e | e
      · exact e.symm
      · linarith [lower d t b γ ht hp hb.le hγ, mul_pos hb e]
    intro i
    have he := (sum_eq_zero_iff_of_nonneg (fun j _ => (hi j).1)).mp hz i (mem_univ i)
    simpa using (hi i).2.mp he
  · intro h
    simp [dissipation, h]

/-- A common shift of the two coefficients preserves the original expression.
No separate sign of the unshifted residual is needed. -/
theorem shifted_lower (d t : ι → ℝ) (b γ c : ℝ) (ht : ∀ i, 0 < t i)
    (hp : ∏ i, t i = 1) (hb : 0 ≤ b + c) (hγ : 0 ≤ γ + c) :
    ∑ i, (d i - c) * (t i - 1)^2 / t i +
      (b + c) * ∑ i, defect ((t i)⁻¹) + (γ + c) * ∑ i, defect (t i) ≤
        dissipation d t b γ := by
  have he : dissipation (fun i => d i - c) t (b + c) (γ + c) = dissipation d t b γ := by
    unfold dissipation
    apply sum_congr rfl
    intro i _
    ring
  rw [← he]
  exact lower _ _ _ _ ht hp hb hγ

/-- A determinant-one two-axis test forces equality of its two crossed
coefficients. Applied to all pairs, the directed stresses differ by a scalar. -/
theorem pair_test (a b : ℝ) (h : ∀ s : ℝ, 0 < s →
    0 ≤ a * (s - 1) + b * (s⁻¹ - 1)) : a = b := by
  have h₂ := h 2 (by norm_num)
  have hh := h (1/2) (by norm_num)
  norm_num at h₂ hh
  by_cases ha : 0 < a
  · have hb : 0 ≤ b := by linarith
    let s := (a + b) / (2 * a)
    have hs : 0 < s := div_pos (by linarith) (by linarith)
    have he : 4 * a * s * (a * (s - 1) + b * (s⁻¹ - 1)) = -(a - b)^2 := by
      have hs' : 2 * a * s = a + b := by
        unfold s
        field_simp
      calc
        _ = (2 * a * s - 2 * a) * (2 * a * s - 2 * b) := by field_simp; ring
        _ = _ := by rw [hs']; ring
    have hn := mul_nonneg (mul_nonneg (show 0 ≤ 4 * a by linarith) hs.le) (h s hs)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (by linarith [sq_nonneg (a - b)]))
  · linarith

/-- A three-axis probe of the form (s²,1/s,1/s). The crossed-coefficient
condition is the sum of two pair tests. A finite choice of s rules out
a negative leading coefficient. Reversing the two directions tests b. -/
theorem triple_test (a b c d : ℝ) (hcd : c - d = 2 * (a - b))
    (h : ∀ s : ℝ, 1 < s → 0 ≤
      a * (s^2 - 1) + b * ((s^2)⁻¹ - 1) + c * (s⁻¹ - 1) + d * (s - 1)) :
    0 ≤ a := by
  by_contra! ha
  let w := |c + 2 * b| + |b| + 1
  have hw : 0 < w := by unfold w; linarith [abs_nonneg (c + 2 * b), abs_nonneg b]
  let s := 1 + w / (-a)
  have hs : 1 < s := lt_add_of_pos_right 1 (div_pos hw (neg_pos.mpr ha))
  have h0 : 0 < s := by linarith
  have he : s^2 * (a * (s^2 - 1) + b * ((s^2)⁻¹ - 1) + c * (s⁻¹ - 1) + d * (s - 1)) =
      (s - 1)^2 * (s * (a * s + (c + 2 * b)) + b) := by
    rw [show d = c - 2 * (a - b) by linarith]
    field_simp
    ring
  have hn := mul_nonneg (sq_nonneg s) (h s hs)
  rw [he] at hn
  have hw' : a * s = a - w := by
    unfold s
    field_simp [ha.ne]
    ring
  have hq : a * s + (c + 2 * b) < -|b| := by
    rw [hw']
    unfold w
    linarith [le_abs_self (c + 2 * b)]
  have hneg : s * (a * s + (c + 2 * b)) + b < 0 := by
    linarith [mul_lt_mul_of_pos_left hq h0, mul_le_mul_of_nonneg_right hs.le (abs_nonneg b),
      le_abs_self b]
  exact (not_lt.mpr hn) (mul_neg_of_pos_of_neg (sq_pos_of_pos (sub_pos.mpr hs)) hneg)

end
end LiMath.Geometry.Transport27
