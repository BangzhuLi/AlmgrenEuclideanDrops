module

public import Frontier.QuadraticWeakTest
public import Frontier.BoundaryEstimate

@[expose] public section

/-! Recover the normalized weak test directly from actual inverse tests
under a local inverse-trace tail budget. No bound on the gradient
of a test envelope enters the final constant. -/
open Set MeasureTheory MeasureTheory.Measure Filter Metric
open scoped Topology ENNReal ContDiff NNReal
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian Crossing.Alex

variable {n : ℕ} {K E U : Set (Model.X n)} {D : Model.X n → Model.X n}
  {j h ψ e : Model.X n → ℝ} {r d s L c A B : ℝ} {a : Model.X n}

private theorem root_absorb_local {b j h z t : ℝ}
    (hb : 0 ≤ b) (hj : 0 ≤ j) (hh : 0 ≤ h) (ht : 0 < t) :
    |z| * rootControl b j h ≤ (4*b + 1) / t * j + t * (z^2*h + z^2) := by
  have hp := sq_nonneg (2 * Real.sqrt (b * j) - t * |z| * Real.sqrt h)
  rw [sub_sq, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (mul_nonneg hb hj),
    Real.sq_sqrt hh,sq_abs] at hp
  have hq := sq_nonneg (Real.sqrt j - t * |z|)
  rw [sub_sq, mul_pow, Real.sq_sqrt hj,sq_abs] at hq
  rw [rootControl,Real.sqrt_mul (mul_nonneg hb hj),div_mul_eq_mul_div,
    ← sub_le_iff_le_add,le_div_iff₀ ht]
  linarith only [hp,hq]

private theorem root_absorb_tail {b j h z t k u : ℝ}
    (hb : 0 ≤ b) (hj : 0 ≤ j) (hh : 0 ≤ h) (ht : 0 < t)
    (hk : 0 ≤ k) (hu : 0 ≤ u) (hz : |z| ≤ 1)
    (hA : z ≠ 0 → h ≤ A+u) (htA : t*(k*A+1) = 1/2) :
    |z| * rootControl b j (k*h) ≤ (4*b + 1) / t * j + (t*k*u + z^2/2) := by
  refine (root_absorb_local hb hj (mul_nonneg hk hh) ht).trans (add_le_add le_rfl ?_)
  have hzu : z^2*h ≤ z^2*A+u := by
    by_cases hz0 : z = 0
    · simpa [hz0] using hu
    have h1 : z^2 ≤ 1 := by nlinarith [sq_abs z, abs_nonneg z]
    linarith only [mul_le_mul_of_nonneg_left (hA hz0) (sq_nonneg z),
      mul_le_mul_of_nonneg_right h1 hu]
  linarith only [mul_le_mul_of_nonneg_left hzu (mul_nonneg ht.le hk),
    congrArg (fun x => x * z^2) htA]

/-- The coefficient only sees the fixed ball, slope, normal margin
and inverse-trace tail constants. -/
def weakBoundaryCost (n : ℕ) (r s L c A B : ℝ) : ℝ :=
  let k := W L ^ 3
  let t := (1/2) / (k*A+1)
  boundaryTestScale n r s L c +
    ((4*(heightScale r : ℝ) + 1)/t * slopeFactor r L + t*k*B)

/-- Local domination of the trace by a constant plus an L¹ remainder of
order d suffices. The target may have empty interior. -/
theorem BoundaryInverse.quadraticWeakTest (hD : BoundaryInverse K E r d D j h ψ)
    (hm : MeasurableSet E)
    (hs : 0 < s) (hb : ∀ y ∈ ball a s, ‖gradient ψ y‖ ≤ L)
    (hc : 0 < c) (hmargin : ∀ z : Model.X n, ‖z‖ ≤ L → ‖normal z‖ + c ≤ 1)
    (hA : 0 ≤ A) (he : IntegrableOn e E volume)
    (hp : ∀ᵐ y ∂volume.restrict E, 0 ≤ e y)
    (hsmall : (∫ y in E, e y) ≤ B*d)
    (htail : ∀ᵐ y ∂volume.restrict E, y ∈ U → h y ≤ A + e y)
    (hU : U ⊆ ball a (s/2)) :
    QuadraticWeakTest U (E.indicator (fun y => D y + a))
      (weakBoundaryCost n r s L c A B * d) := by
  intro f hf hcf hu h1 v w hv hw
  obtain ⟨F,hFi,hpt,hdef⟩ :=
    hD.test a s L c hs hb hc hmargin f hf (hu.trans hU) 1 one_pos h1 v w hv hw
  let b := (heightScale r : ℝ)
  let p := slopeFactor r L
  let k := W L ^ 3
  let t := (1/2) / (k*A+1)
  let Q := (4*b+1)/t
  have hb0 : 0 ≤ b := (heightScale r).2
  have hp0 : 0 ≤ p := by unfold p slopeFactor; positivity
  have hk0 : 0 ≤ k := pow_nonneg (W_pos _).le _
  have hkp : 0 < k*A+1 := by positivity
  have ht : 0 < t := by unfold t; positivity
  have hQ : 0 ≤ Q := by unfold Q; positivity
  have htk := mul_nonneg ht.le hk0
  have htA : t*(k*A+1) = 1/2 := div_mul_cancel₀ _ hkp.ne'
  have hsq : Integrable (fun y => f y ^ 2) volume :=
    (hf.continuous.pow 2).integrable_of_hasCompactSupport (by
      simp_rw [sq]
      exact hcf.mul_right)
  have hsq' : IntegrableOn (fun y => f y ^ 2) E volume := hsq.integrableOn
  have hpt' : ∀ᵐ y ∂volume.restrict E, ‖F y‖ ≤
      Q * (p * j y) + (t*k*e y + f y ^ 2/2) := by
    filter_upwards [hpt,hD.weak.pos,hD.weak.hpos,hp,htail] with y hy hj hh he' hta
    rw [Real.norm_eq_abs]
    exact hy.trans (root_absorb_tail hb0 (mul_nonneg hp0 hj) hh ht hk0 he' (h1 y)
      (fun hfy => hta (hu (subset_tsupport f hfy))) htA)
  have hi₁ := (hD.weak.cost.const_mul p).const_mul Q
  have hi₂ := he.const_mul (t*k)
  have hi₃ := hsq'.div_const 2
  have hi₂₃ : Integrable (fun y => t*k*e y + f y ^ 2/2) (volume.restrict E) := hi₂.add hi₃
  have hh := norm_integral_le_of_norm_le (hi₁.add hi₂₃) hpt'
  simp only [Pi.add_apply] at hh
  rw [Real.norm_eq_abs,integral_add hi₁ hi₂₃,integral_const_mul,integral_const_mul,
    integral_add hi₂ hi₃,integral_const_mul,integral_div] at hh
  have hh' := hh.trans (add_le_add (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hD.weak.small hp0) hQ)
    (add_le_add (mul_le_mul_of_nonneg_left hsmall htk)
      (div_le_div_of_nonneg_right (setIntegral_le_integral hsq
        (Eventually.of_forall fun _ => sq_nonneg _)) (by norm_num))))
  have hend := (abs_sub _ _).trans (add_le_add hdef hh')
  rw [add_sub_cancel_right] at hend
  have heq : (fun y => fderiv ℝ f y v * inner ℝ (E.indicator (fun x => D x+a) y) w) =
      E.indicator (fun y => fderiv ℝ f y v * inner ℝ (D y+a) w) := by
    ext y
    by_cases hy : y ∈ E <;> simp [hy]
  rw [heq,integral_indicator hm]
  refine hend.trans_eq ?_
  change _ = (boundaryTestScale n r s L c + (Q*p+t*k*B)) * d + _
  ring

/-- Recenter the physical target and change to the signed convention of
the oscillation estimate. No regularity is needed for the translated set. -/
theorem QuadraticWeakTest.align_inverse {X : Model.X n → Model.X n}
    (ht : QuadraticWeakTest U (E.indicator (fun y => D y+a)) d)
    (hX : ∀ y, X y = y + D y) :
    QuadraticWeakTest ((fun y => y+a) ⁻¹' U)
      (((fun y => y+a) ⁻¹' E).indicator (fun y => y-X (y+a))) d := by
  intro f hf hc hu h1 v w hv hw
  let g := fun y => f (y + -a)
  have hg : ContDiff ℝ 1 g := hf.comp (contDiff_id.add contDiff_const)
  have hs : tsupport g ⊆ U := by
    change tsupport (f ∘ (Homeomorph.addRight (-a))) ⊆ U
    rw [tsupport_comp_eq_preimage]
    intro x hx
    have hx' : x + -a ∈ tsupport f := hx
    have hy : x + -a + a ∈ U := hu hx'
    simpa using hy
  have he := ht g hg (hc.comp_homeomorph (Homeomorph.addRight (-a))) hs
    (fun _ => h1 _) v w hv hw
  rw [← integral_add_right_eq_self _ (-a), ← integral_add_right_eq_self (fun y => f y^2) (-a)]
  have eq (y : Model.X n) :
      ((fun z => z+a) ⁻¹' E).indicator (fun z => z-X (z+a)) (y + -a) =
        -(E.indicator (fun z => D z+a) y) := by
    by_cases hy : y ∈ E
    · simp [hy,hX]
      abel
    · simp [hy]
  simp only [eq,inner_neg_left,mul_neg,integral_neg,abs_neg]
  simpa only [g,fderiv_comp_add_right] using he


end Crossing.Contact
end
