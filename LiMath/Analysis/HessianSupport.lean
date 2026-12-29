module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.LocalExtr.Rolle
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-! A lower Hessian bound gives global quadratic support in a real Hilbert space. -/
open Set
open scoped ContDiff
noncomputable section
namespace LiMath.Analysis

/-- Second-order remainder on the unit interval, via two applications of Rolle. -/
private theorem unit_remainder {f d a : ℝ → ℝ} {b : ℝ}
    (hf : ∀ u, HasDerivAt f (d u) u)
    (hd : ∀ u, HasDerivAt d (a u) u)
    (ha : ∀ u, 2*b ≤ a u) : b ≤ f 1 - f 0 - d 0 := by
  let c := f 1 - f 0 - d 0
  let F := fun u => f u - (d 0 * u + c * u^2)
  let D := fun u => d u - (d 0 + 2*c*u)
  have hF (u) : HasDerivAt F (D u) u := by
    have h := ((hasDerivAt_id' u).const_mul (d 0)).add ((hasDerivAt_pow 2 u).const_mul c)
    convert (hf u).sub h using 1
    unfold D
    norm_num
    ring
  have hD (u) : HasDerivAt D (a u - 2*c) u := by
    simpa only [D,mul_one] using!
      (hd u).sub (((hasDerivAt_id' u).const_mul (2*c)).const_add (d 0))
  have he : F 0 = F 1 := by unfold F c; ring
  obtain ⟨u,hu,hz⟩ := exists_hasDerivAt_eq_zero zero_lt_one
    (fun x _ => (hF x).continuousAt.continuousWithinAt) he (fun x _ => hF x)
  have hh : D 0 = D u := by rw [hz]; simp [D]
  obtain ⟨v,_,hv⟩ := exists_hasDerivAt_eq_zero hu.1
    (fun x _ => (hD x).continuousAt.continuousWithinAt) hh (fun x _ => hD x)
  change b ≤ c
  linarith only [hv, ha v]

/-- A lower bound on the derivative of the gradient, as a quadratic form,
gives the corresponding second-order remainder everywhere. The real constant
`m` may be negative. No finite-dimensional hypothesis is used. -/
theorem quadratic_support_of_hessian_lower {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [CompleteSpace X] {g : X → ℝ} {m : ℝ}
    (h2 : ContDiff ℝ 2 g)
    (hh : ∀ z w : X, m * ‖w‖ ^ 2 ≤ inner ℝ (fderiv ℝ (gradient g) z w) w)
    (x y : X) :
    (m / 2) * ‖y - x‖ ^ 2 ≤ g y - g x - inner ℝ (gradient g x) (y - x) := by
  let w := y - x
  let p := fun t : ℝ => x + t • w
  have hg : ContDiff ℝ 1 (gradient g) :=
    (InnerProductSpace.toDual ℝ X).symm.toContinuousLinearEquiv.contDiff.comp
      (h2.fderiv_right le_rfl)
  have hp (t) : HasDerivAt p w t := by
    simpa only [one_smul] using (((hasDerivAt_id' t).smul_const w).const_add x)
  have hf (t) : HasDerivAt (g ∘ p) (inner ℝ (gradient g (p t)) w) t :=
    (h2.differentiable (by decide) (p t)).hasGradientAt.hasFDerivAt.comp_hasDerivAt t (hp t)
  have hd (t) : HasDerivAt (fun u => inner ℝ (gradient g (p u)) w)
      (inner ℝ (fderiv ℝ (gradient g) (p t) w) w) t := by
    have hdg := hg.differentiable one_ne_zero (p t)
    simpa only [inner_zero_right,zero_add,Function.comp_apply] using
      ((hdg.hasFDerivAt.comp_hasDerivAt t (hp t)).inner ℝ (hasDerivAt_const t w))
  have hu := unit_remainder (b := (m/2) * ‖w‖^2) hf hd (fun t => by
    linarith only [hh (p t) w])
  simpa only [Function.comp_apply,p,one_smul,zero_smul,add_zero,w,add_sub_cancel] using hu

end LiMath.Analysis
end

