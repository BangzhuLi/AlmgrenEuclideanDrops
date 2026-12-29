module

public import Frontier.CapBlending
public import Mathlib.Analysis.Calculus.Deriv.Inv

@[expose] public section

/-! A bounded positive-part flux amplitude with a uniform first-order
lower bound for the derivative over the retained layer. -/
open Set Filter MeasureTheory
open scoped Topology
noncomputable section
namespace Crossing.Contact

theorem exists_outer_amplitude {a : ℝ} (ha : 0 < a) :
    ∃ f : ℝ → ℝ, ContDiff ℝ 1 f ∧
      (∀ s, f s ∈ Icc 0 (min 1 ((max 0 s)^2))) ∧
      (∀ s, 0 ≤ deriv f s) ∧ (∀ s ∈ Icc a 1, s ≤ 2 * deriv f s) := by
  obtain ⟨q,hq,hq0,hq1,hq2,hq3⟩ := exists_capCutoff ha
  let g := fun s : ℝ => s^2 / (1+s^2)
  have hg : ContDiff ℝ 1 g := (contDiff_id.pow 2).div
    (contDiff_const.add (contDiff_id.pow 2)) (fun s => by positivity)
  have hd (s : ℝ) : deriv (fun z => q z * g z) s =
      deriv q s * g s + q s * (2*s / (1+s^2)^2) := by
    have h : HasDerivAt (fun x : ℝ => x^2) (2*s) s := by
      simpa using! (hasDerivAt_id' s).pow 2
    have h' : HasDerivAt g (2*s/(1+s^2)^2) s := by
      convert h.div (h.const_add 1) (by positivity) using 1
      ring
    exact (((hq.differentiable one_ne_zero s).hasDerivAt).mul h').deriv
  refine ⟨fun s => q s * g s,hq.mul hg,?_,?_,?_⟩
  · intro s
    have h0 : 0 ≤ g s := by unfold g; positivity
    refine ⟨mul_nonneg (hq0 s).1 h0,?_⟩
    change q s * g s ≤ min 1 ((max 0 s)^2)
    rcases le_total s 0 with hs|hs
    · rw [(hq2 _ hs).1,zero_mul]
      exact le_min zero_le_one (sq_nonneg _)
    rw [max_eq_right hs]
    refine (mul_le_of_le_one_left h0 (hq0 s).2).trans (le_min ?_ ?_)
    · exact (div_le_iff₀ (by positivity : 0 < 1+s^2)).mpr (by linarith)
    · exact div_le_self (sq_nonneg _) (by linarith [sq_nonneg s])
  · intro s
    rw [hd]
    rcases le_total s 0 with hs|hs
    · rw [(hq2 _ hs).1,(hq2 _ hs).2,zero_mul,zero_mul,add_zero]
    · exact add_nonneg (mul_nonneg (hq1 s).1 (by unfold g; positivity))
        (mul_nonneg (hq0 s).1 (by positivity))
  · intro s hs
    rw [hd,(hq3 s hs.1).1,(hq3 s hs.1).2,zero_mul,zero_add,one_mul,
      ← mul_div_assoc,le_div_iff₀ (by positivity)]
    have h : 0 ≤ s := ha.le.trans hs.1
    have hb : (1+s^2)^2 ≤ 4 := by
      have hx : s^2 ≤ 1 := by nlinarith [hs.2]
      nlinarith [sq_nonneg s]
    linarith only [mul_le_mul_of_nonneg_left hb h]

end Crossing.Contact
end
