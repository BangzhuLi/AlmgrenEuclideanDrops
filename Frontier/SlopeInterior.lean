module

public import Frontier.SlopeScalar
public import Frontier.SlopeCutoff

@[expose] public section

/-! The unweighted interior part of Paper I, Lemma 9.2, for one bounded
target. The estimate has no dependence on the global forward slope bound. -/
open Set Filter MeasureTheory Metric LiMath.Analysis
open MeasureTheory.Measure
open scoped Topology ContDiff NNReal ENNReal
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian Crossing.Alex
variable {n : ℕ} {K E : Set (Model.X n)} {p T q V : Model.X n → Model.X n}
  {φ Φ ψ β J g : Model.X n → ℝ} {H U : Model.X n → Model.X n →L[ℝ] Model.X n}
  {B R L : ℝ≥0} {C A M : ℝ}

variable {χ : Model.X n → ℝ} {P : Model.X n × Model.X n → Model.X n}
  {D Q : Model.X n →L[ℝ] Model.X n} {y z x e : Model.X n}
  {b s d : ℝ}

variable {u : Model.X n → Model.X n} {L₀ : ℝ≥0} {r δ P₀ v : ℝ}

def slopeInteriorScale (n : ℕ) (C M r b P₀ v : ℝ) :=
  (C + n * |slopeRootScale r b P₀ v|) * (3 * (M + 1))

private theorem slope_scale_le (n : ℕ) (hc : 0 ≤ C) (hm : 0 ≤ M)
    (hd : 0 ≤ d) (ha : 0 ≤ A) :
    C * (3 * (M+1) * A) * d + n * (3 * (M+1) * A) *
      (slopeRootScale r b P₀ v * Real.sqrt d) ≤
      slopeInteriorScale n C M r b P₀ v * A * (Real.sqrt d + d) := by
  let t := slopeRootScale r b P₀ v
  let w := 3 * (M+1) * A
  have hw : 0 ≤ w := by unfold w; positivity
  have h := (mul_le_mul_of_nonneg_left (le_abs_self t)
    (mul_nonneg (mul_nonneg (Nat.cast_nonneg n) hw) (Real.sqrt_nonneg d)))
  have h₁ := mul_nonneg (mul_nonneg hc hw) (Real.sqrt_nonneg d)
  have h₂ := mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg n) hw) (abs_nonneg t)) hd
  unfold slopeInteriorScale
  dsimp only [t,w] at h h₁ h₂
  linarith only [h,h₁,h₂]

theorem core_displacement
    (hk : Model.body K) (hr : K ⊆ closedBall 0 r)
    (hl : LipschitzOnWith L₀ u K) (hs : Supports (envelope K) u K)
    (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (he : Bornology.IsBounded E) (hf : Model.finitePerimeter E)
    (hper : (Model.perimeter E).toReal ≤ P₀) (hvol : volume.real E ≤ v)
    (ht : TransportConclusion volume K E (slope (envelope K) u δ) φ Φ ψ H U L R)
    (hd : TransportDefect K E (slope (envelope K) u δ) Φ ψ H U
      (fun x => (height (envelope K) δ x * W (slope (envelope K) u δ x))⁻¹) J)
    (hdef : inverseLoss E ψ U + (∫ x in K, J x) = d)
    (hC : SlopeControl n (extensionScale n r) b s C) (hχ : SlopeCut χ b s)
    (hcore : ∀ x ∈ interior K, x ∈ tsupport V →
      let z := slope (envelope K) u δ x
      χ z = 1 ∧ fderiv ℝ χ z = 0 ∧ ‖z‖ ≤ b)
    (hV : ContDiff ℝ 1 V) (hm : 0 ≤ M)
    (hv : ∀ x, ‖V x‖ ≤ M) (hv' : ∀ x, ‖fderiv ℝ V x‖ ≤ M)
    (hg : LipschitzWith B g) (hA : ∀ z, ‖g z‖ ≤ A) :
    |∫ x in K, g (gradient Φ (slope (envelope K) u δ x) - x) * Model.divField V x| ≤
      slopeInteriorScale n C M r b P₀ v * (A + B) * (Real.sqrt d + d) := by
  have ha := (norm_nonneg _).trans (hA 0)
  have hd' : 0 ≤ d := (add_nonneg hd.inverse_nonneg (integral_nonneg_of_ae hd.nonneg)).trans_eq hdef
  by_cases h₀ : A = 0
  · have hzero (z) : g z = 0 := norm_le_zero_iff.mp ((hA z).trans_eq h₀)
    simp only [hzero,zero_mul,integral_zero,abs_zero]
    unfold slopeInteriorScale
    have hc := hC.pos
    positivity
  have hpos := ha.lt_of_ne (Ne.symm h₀)
  obtain ⟨_,_,_,_,_,_,_,_,_,hlip⟩ := coordinate_bounds hk.1 hδ (envelope_le hk.1) hs hl
  have hy := (gradient_measurable Φ).comp_aemeasurable
    (hlip.continuousOn.aemeasurable (μ := volume) hk.1.measurableSet)
  refine smooth_weight_transfer hk.1 hy hV hg hA ?_
  intro f hf' h₁ h₂
  obtain ⟨h₃,h₄⟩ := displacementWeight_bound hV hf' (M := M+1) (b := A+B)
    (by positivity) (fun x => (hv x).trans (le_add_of_nonneg_right zero_le_one))
    (fun x => (hv' x).trans (le_add_of_nonneg_right zero_le_one))
    (fun x => (h₁ x).trans (le_add_of_nonneg_right B.coe_nonneg))
    (fun x => (h₂ x).trans (le_add_of_nonneg_left ha))
  exact (smooth_core_displacement hk hr hl hs hδ hδ' he hf hper hvol ht hd hdef hC hχ
    hcore hV hf' (by positivity) h₃ h₄).trans
    (slope_scale_le n hC.pos.le hm hd' (by positivity))

end Crossing.Contact
end
