module

public import Mathlib.Analysis.Calculus.LocalExtr.Rolle
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

@[expose] public section

/-!
The fourth-order remainder at a pair of double zeros on the unit interval.
Only pointwise derivatives are used. The fourth derivative need not be continuous.
-/

open Set

namespace LiMath.Analysis

private theorem between_zeros {g h : ℝ → ℝ} {u v : ℝ}
    (hg : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt g (h t) t)
    (hu : 0 ≤ u) (hv : v ≤ 1) (huv : u < v) (hgu : g u = 0) (hgv : g v = 0) :
    ∃ r ∈ Ioo u v, h r = 0 :=
  exists_hasDerivAt_eq_zero huv
    (fun t ht => (hg t ⟨hu.trans ht.1, ht.2.trans hv⟩).continuousAt.continuousWithinAt)
    (hgu.trans hgv.symm)
    (fun t ht => hg t ⟨hu.trans ht.1.le, ht.2.le.trans hv⟩)

variable {f d a b c : ℝ → ℝ}

/-- Subtract the quartic with matching initial acceleration and double zeros
at the endpoints. Four rounds of Rolle give the exact remainder. -/
theorem double_zero_fourth_eq
    (h0 : f 0 = 0) (h1 : f 1 = 0) (hd0 : d 0 = 0) (hd1 : d 1 = 0)
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt f (d t) t)
    (hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt d (a t) t)
    (ha : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt a (b t) t)
    (hb : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt b (c t) t) :
    ∃ t ∈ Ioo (0 : ℝ) 1, c t = 12 * a 0 := by
  let F := fun t : ℝ => f t - a 0 / 2 * (t^4 - 2 * t^3 + t^2)
  let D := fun t : ℝ => d t - a 0 * (2 * t^3 - 3 * t^2 + t)
  let A := fun t : ℝ => a t - a 0 * (6 * t^2 - 6 * t + 1)
  let B := fun t : ℝ => b t - a 0 * (12 * t - 6)
  let C := fun t : ℝ => c t - 12 * a 0
  have hF : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt F (D t) t := by
    intro t ht
    have hp := (((hasDerivAt_pow 4 t).sub ((hasDerivAt_pow 3 t).const_mul 2)).add
      (hasDerivAt_pow 2 t)).const_mul (a 0 / 2)
    convert (hf t ht).sub hp using 1
    unfold D
    norm_num only
    ring
  have hD : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt D (A t) t := by
    intro t ht
    have hp := ((((hasDerivAt_pow 3 t).const_mul 2).sub
      ((hasDerivAt_pow 2 t).const_mul 3)).add (hasDerivAt_id' t)).const_mul (a 0)
    convert (hd t ht).sub hp using 1
    unfold A
    norm_num only
    ring
  have hA : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt A (B t) t := by
    intro t ht
    have hp := ((((hasDerivAt_pow 2 t).const_mul 6).sub
      ((hasDerivAt_id' t).const_mul 6)).add_const 1).const_mul (a 0)
    convert (ha t ht).sub hp using 1
    unfold B
    norm_num only
    ring
  have hB : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt B (C t) t := by
    intro t ht
    have hp := (((hasDerivAt_id' t).const_mul 12).sub_const 6).const_mul (a 0)
    convert (hb t ht).sub hp using 1
    unfold C
    ring
  have hF0 : F 0 = 0 := by simp [F, h0]
  have hF1 : F 1 = 0 := by norm_num [F, h1]
  have hD0 : D 0 = 0 := by simp [D, hd0]
  have hD1 : D 1 = 0 := by norm_num [D, hd1]
  have hA0 : A 0 = 0 := by simp [A]
  obtain ⟨u, ⟨hu,hu'⟩, hDu⟩ := between_zeros hF le_rfl le_rfl zero_lt_one hF0 hF1
  obtain ⟨v, ⟨hv,hv'⟩, hAv⟩ := between_zeros hD le_rfl hu'.le hu hD0 hDu
  obtain ⟨w, ⟨hw,hw'⟩, hAw⟩ := between_zeros hD hu.le le_rfl hu' hDu hD1
  obtain ⟨r, ⟨hr,hr'⟩, hBr⟩ :=
    between_zeros hA le_rfl (hv'.trans hu').le hv hA0 hAv
  obtain ⟨s, ⟨hs,hs'⟩, hBs⟩ :=
    between_zeros hA hv.le hw'.le (hv'.trans hw) hAv hAw
  obtain ⟨t, ⟨ht,ht'⟩, hCt⟩ :=
    between_zeros hB hr.le (hs'.trans hw').le (hr'.trans hs) hBr hBs
  exact ⟨t, ⟨hr.trans ht, ht'.trans (hs'.trans hw')⟩, sub_eq_zero.mp hCt⟩

/-- Sharp upper bound on the acceleration at a double zero with a second
double zero one unit away. -/
theorem double_zero_fourth {M : ℝ}
    (h0 : f 0 = 0) (h1 : f 1 = 0) (hd0 : d 0 = 0) (hd1 : d 1 = 0)
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt f (d t) t)
    (hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt d (a t) t)
    (ha : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt a (b t) t)
    (hb : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt b (c t) t)
    (hM : ∀ t ∈ Icc (0 : ℝ) 1, c t ≤ M) : 12 * a 0 ≤ M := by
  obtain ⟨t, ht, h⟩ := double_zero_fourth_eq h0 h1 hd0 hd1 hf hd ha hb
  exact h.ge.trans (hM t ⟨ht.1.le, ht.2.le⟩)

end LiMath.Analysis

