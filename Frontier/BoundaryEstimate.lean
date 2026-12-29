module

public import Frontier.RealizeBoundary

@[expose] public section

/-! Bounds for arbitrary local scalar tests of the inverse displacement. -/

open Set Filter MeasureTheory MeasureTheory.Measure Metric LiMath.Analysis
open scoped Topology NNReal ENNReal
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian Crossing.Alex

variable {n : ℕ} {K E : Set (Model.X n)} {p T : Model.X n → Model.X n}
    {φ Φ ψ β J f : Model.X n → ℝ} {H U : Model.X n → Model.X n →L[ℝ] Model.X n}
    {B C R : ℝ≥0} {Y : ℕ → Model.X n → Model.X n} {v w : Model.X n} {M L : ℝ}

variable {a : Model.X n} {s c d Q : ℝ}

variable {D : Model.X n → Model.X n} {j h A : Model.X n → ℝ} {r t : ℝ}

/-- Keeping the test amplitude in both Young inequalities allows
the Hessian density to be integrated against a smooth envelope. -/
private theorem weighted_root_young {b j h z A t : ℝ}
    (hb : 0 ≤ b) (hj : 0 ≤ j) (hh : 0 ≤ h) (ha : z^2 ≤ A) (ht : 0 < t) :
    |z| * rootControl b j h ≤ (4*b + 1) / t * j + t * (A*h + A) := by
  have hp := sq_nonneg (2 * Real.sqrt (b * j) - t * |z| * Real.sqrt h)
  rw [sub_sq, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (mul_nonneg hb hj),
    Real.sq_sqrt hh,sq_abs] at hp
  have hq := sq_nonneg (Real.sqrt j - t * |z|)
  rw [sub_sq, mul_pow, Real.sq_sqrt hj,sq_abs] at hq
  have hA := mul_le_mul_of_nonneg_left ha (sq_nonneg t)
  have hB := mul_le_mul_of_nonneg_right hA hh
  rw [rootControl,Real.sqrt_mul (mul_nonneg hb hj),div_mul_eq_mul_div,
    ← sub_le_iff_le_add,le_div_iff₀ ht]
  linarith only [hp,hq,hA,hB]

/-- Core estimate suitable for testing a mollified displacement against
a signed multiplier. The current target is allowed to have empty interior.
The positive normal margin can be chosen by uniform_normal_margin. -/
theorem BoundaryInverse.estimate (hD : BoundaryInverse K E r d D j h ψ)
    (hs : 0 < s) (hb : ∀ y ∈ ball a s, ‖gradient ψ y‖ ≤ L)
    (hc : 0 < c) (hmargin : ∀ z : Model.X n, ‖z‖ ≤ L → ‖normal z‖ + c ≤ 1)
    (hf : ContDiff ℝ 1 f) (ha : tsupport f ⊆ ball a (s / 2))
    (hM : 0 < M) (hm : ∀ y, |f y| ≤ M)
    (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1)
    (hA : ContDiff ℝ 1 A) (hk : HasCompactSupport A) (henv : ∀ y, f y ^ 2 ≤ A y)
    (ht : 0 < t) :
    |∫ y in E, fderiv ℝ f y v * inner ℝ (D y + a) w| ≤
      M * boundaryTestScale n r s L c * d +
      ((4 * (heightScale r : ℝ) + 1) / t * (slopeFactor r L * d) +
        t * (W L ^ 3 * (∫ y, ‖fderiv ℝ A y‖) + ∫ y, A y)) := by
  have hpos (y) : 0 ≤ A y := (sq_nonneg _).trans (henv y)
  obtain ⟨F,_,hpt,hdef⟩ := hD.test a s L c hs hb hc hmargin f hf ha M hM hm v w hv hw
  obtain ⟨hi,hle⟩ := hD.weighted A hA hk hpos
  have hiA : Integrable A := hA.continuous.integrable_of_hasCompactSupport hk
  let b := (heightScale r : ℝ)
  let p := slopeFactor r L
  let k := W L ^ 3
  let Q := (4*b + 1) / t
  have hb0 : 0 ≤ b := (heightScale r).2
  have hp : 0 ≤ p := by unfold p slopeFactor; positivity
  have hk0 : 0 ≤ k := (pow_nonneg (W_pos _).le _)
  have hQ : 0 ≤ Q := by unfold Q; positivity
  have hpt' : ∀ᵐ y ∂volume.restrict E, ‖F y‖ ≤
      Q * (p * j y) + t * (k * (A y * h y) + A y) := by
    filter_upwards [hpt,hD.weak.pos,hD.weak.hpos] with y hy hj hh
    rw [Real.norm_eq_abs,show k * (A y * h y) = A y * (k * h y) by ring]
    exact hy.trans (weighted_root_young hb0 (mul_nonneg hp hj) (mul_nonneg hk0 hh) (henv y) ht)
  have hi₁ := hD.weak.cost.const_mul p
  have hi₂ := hi.const_mul k
  have hi₃ : Integrable (fun y => k * (A y * h y) + A y) (volume.restrict E) :=
    hi₂.add hiA.integrableOn
  have hh := norm_integral_le_of_norm_le ((hi₁.const_mul Q).add (hi₃.const_mul t)) hpt'
  simp only [Pi.add_apply] at hh
  rw [Real.norm_eq_abs,integral_add (hi₁.const_mul Q) (hi₃.const_mul t),
    integral_const_mul,integral_const_mul,integral_const_mul,integral_add hi₂ hiA.integrableOn,
    integral_const_mul] at hh
  have hle' := setIntegral_le_integral (s := E) hiA (Eventually.of_forall hpos)
  have hh' := hh.trans (add_le_add (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hD.weak.small hp) hQ)
    (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hle hk0) hle') ht.le))
  have hend := (abs_sub _ _).trans (add_le_add hdef hh')
  rw [add_sub_cancel_right] at hend
  exact hend

end Crossing.Contact
end
