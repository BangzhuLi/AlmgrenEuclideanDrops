module

public import Frontier.MovingFrame
public import Frontier.ApproxDefect

@[expose] public section

/-! Applying the moving-metric estimate to the same inverse derivative
that occurs in the weighted transport defect. -/
noncomputable section
namespace Crossing.MetricOT

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {G H U : Module.End ℝ X} {ρ : ℝ}

theorem SpectralPair.metric_unit (hsp : SpectralPair G H U) : IsUnit G := by
  obtain ⟨S,R,_,_,_,_,_,hsg,hsr,hrs,_⟩ := hsp
  have hs : IsUnit S := ⟨⟨S,R,hsr,hrs⟩,rfl⟩
  exact hsg ▸ hs.mul hs

/-- Canonical inverse with the ordinary operator norm bound.
Invertibility follows from the positive metric in the spectral pair. -/
theorem SpectralPair.moving_metric_inverse [FiniteDimensional ℝ X]
    (hsp : SpectralPair G H U) (hρ : ‖LinearMap.toContinuousLinearMap (Ring.inverse G)‖ ≤ ρ) :
    let N := Ring.inverse G * U
    let e := LinearMap.trace ℝ X N - Module.finrank ℝ X
    0 ≤ e ∧ (∀ v, 0 ≤ inner ℝ (U v) v) ∧
    ∀ v, ‖(N - 1) v‖ ≤
      4 * Real.sqrt (ρ * e * inner ℝ (U v) v) + 2 * Real.sqrt e * ‖v‖ :=
  hsp.moving_metric (Ring.inverse_mul_cancel G hsp.metric_unit) hρ

end Crossing.MetricOT

namespace Crossing.Contact
open Crossing.MetricOT

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] {G H U D : Module.End ℝ X} {b J ρ : ℝ}

/-- Replace the trace excess by its measurable upper bound J/b.
Only positivity of the weight is used. D is any certified left inverse,
for example the derivative of an inverse coordinate chart. -/
theorem InverseExcess.moving_metric_bound (hx : InverseExcess G H U b J)
    (hsp : SpectralPair G H U) (hb : 0 < b) (hD : D * G = 1)
    (hρ : ‖LinearMap.toContinuousLinearMap D‖ ≤ ρ) :
    ∀ v, ‖(D * U - 1) v‖ ≤
      4 * Real.sqrt (ρ * (J / b) * inner ℝ (U v) v) + 2 * Real.sqrt (J / b) * ‖v‖ := by
  obtain ⟨A,_,_,hgn,_,hj⟩ := hx
  have heq : D * U = A := by rw [← hgn, ← mul_assoc, hD, one_mul]
  let e := LinearMap.trace ℝ X (D * U) - Module.finrank ℝ X
  have hle : e ≤ J / b := by
    rw [le_div_iff₀ hb, mul_comm]
    unfold e
    rw [heq]
    exact hj
  have hρ0 := (norm_nonneg _).trans hρ
  obtain ⟨_,hu,hbound⟩ := hsp.moving_metric hD hρ
  intro v
  refine (hbound v).trans (add_le_add ?_ ?_)
  · exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle hρ0) (hu v))) (by norm_num)
  · exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hle) (by norm_num)) (norm_nonneg _)

/-- Bridge from the transport Hessian and determinant hypotheses.
The identity U(HG) = G follows from the witness of InverseExcess. -/
theorem InverseExcess.moving_metric_of_jacobian (hx : InverseExcess G H U b J)
    (hg : G.IsSymmetric) (hp : ∀ x, x ≠ 0 → 0 < inner ℝ (G x) x)
    (hh : H.IsSymmetric) (hHp : ∀ x, 0 ≤ inner ℝ x (H x))
    (hd : LinearMap.det (H * G) = 1) (hb : 0 < b)
    (hρ : ‖LinearMap.toContinuousLinearMap (Ring.inverse G)‖ ≤ ρ) :
    ∀ v, ‖(Ring.inverse G * U - 1) v‖ ≤
      4 * Real.sqrt (ρ * (J / b) * inner ℝ (U v) v) + 2 * Real.sqrt (J / b) * ‖v‖ := by
  have hu : U * (H * G) = G := by
    obtain ⟨_,hinv,_,hgn,_⟩ := hx
    rw [← hgn, mul_assoc, hinv, mul_one]
  have hsp := spectral_pair hg hp hh hHp hd hu
  exact hx.moving_metric_bound hsp hb (Ring.inverse_mul_cancel G hsp.metric_unit) hρ

end Crossing.Contact
end
