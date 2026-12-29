module

public import Frontier.SlopeDiagonal
public import Frontier.WeakInverse

@[expose] public section

/-! Bound the regular test error by a weighted product of the two
densities from the common transport certificate. -/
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

variable {a w r j : ℝ}
theorem slope_direction_root (hs : Q.toLinearMap.IsSymmetric)
    (hu : ∀ v, 0 ≤ inner ℝ (Q v) v) (hz : ‖z‖ ≤ b)
    (hj : 0 ≤ j) (ha : 0 ≤ a) (hr : 0 ≤ r) (hw : w⁻¹ ≤ a)
    (hd : ∀ v, ‖D (Q v) - v‖ ≤ 4 * Real.sqrt (r * (j/w) * inner ℝ (Q v) v) +
      2 * Real.sqrt (j/w) * ‖v‖) (e : Model.X n) (he : ‖e‖ ≤ 1) :
    ‖D (Q e) - e‖ ≤ rootControl r (a * j) (W b ^ 3 * inverseCost z Q) := by
  have hw' : j / w ≤ a * j := by
    rw [div_eq_mul_inv,mul_comm]
    exact mul_le_mul_of_nonneg_right hw hj
  refine (hd e).trans ((le_trans (b := rootControl r (j/w) (inner ℝ (Q e) e)) ?_)
    (rootControl_mono hr (mul_nonneg ha hj) (hu e) hw' (inverse_cost_controls hs hu he hz)))
  exact add_le_add le_rfl (mul_le_of_le_one_right (by positivity) he)

theorem slope_regular_error (hV : ContDiff ℝ 1 V) (hg : ContDiff ℝ 1 g)
    (hp : ∀ u, ‖fderiv ℝ (displacementWeight V g) u‖ ≤ M) (hm : 0 ≤ M)
    (ht : TransportConclusion volume K E p φ Φ ψ H U L R)
    (hT : LipschitzWith B T) (ha : 0 ≤ a) (hr : 0 ≤ r)
    (hc : ∀ x ∈ interior K, x ∈ tsupport V → χ (p x) = 1 ∧ fderiv ℝ χ (p x) = 0 ∧
      ‖p x‖ ≤ b ∧ (β x)⁻¹ ≤ a)
    (hpair : ∀ᵐ y ∂volume.restrict E,
      let x := T (gradient ψ y)
      x ∈ interior K ∧ gradient ψ y = p x ∧ gradient Φ (p x) = y ∧ 0 ≤ J x ∧
      0 < β x ∧ ∃ D : Model.X n →L[ℝ] Model.X n,
        HasFDerivWithinAt (fun z => T (gradient ψ z) - z) D
          {z | DifferentiableAt ℝ ψ z} y ∧
        ∀ v, ‖D v‖ ≤ 4 * Real.sqrt (r * (J x / β x) * inner ℝ (U y v) v) +
          2 * Real.sqrt (J x / β x) * ‖v‖) :
    ∀ᵐ y ∂volume.restrict E,
      let x := T (gradient ψ y)
      |slopeDiv χ (displacementWeight V g) y (gradient ψ y) x
        (fderiv ℝ T (gradient ψ y)) (U y) - g (y-x) * Model.divField V x| ≤
      n * M * rootControl r (a * J x) (W b ^ 3 * inverseCost (gradient ψ y) (U y)) := by
  filter_upwards [hpair,differentiable_at_backward_ae ht hT,
      ae_restrict_of_ae ht.inverse_hessian.2] with y hy hyT hU
  obtain ⟨hx,hpx,_,hJ,_,D',hD,hD'⟩ := hy
  have hc' := hc _ hx
  rw [← hpx] at hc'
  refine slopeDiv_diagonal hV hg (hp _) hm
    (fun h => ⟨(hc' h).1,(hc' h).2.1⟩) ?_ (rootControl_nonneg _ _ _)
  intro h
  rw [target_displacement_deriv_eq ht.backward.2 hU hyT hD] at hD'
  exact slope_direction_root hU.2.2.2.1
    (fun t => by rw [real_inner_comm]; exact hU.2.2.1 t) (hc' h).2.2.1 hJ ha hr
    (hc' h).2.2.2 hD'

end Crossing.Contact
end
