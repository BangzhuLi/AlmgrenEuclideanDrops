module

public import Frontier.DCoordinate
public import Frontier.Normal

@[expose] public section

open Set Filter
open scoped Topology
noncomputable section
namespace Crossing.Jacobian
open LiMath.Geometry.StressMetric
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] {s : X → ℝ} {p u : X → X} {x : X}
    {F : X → ℝ} {K : Set X}

/-- The two geometric identities and the lower bound from §4 hold at
ordinary differentiability points. B is computed from the actual normal. -/
theorem metric_of_coordinate (hi : x ∈ interior K)
    (hF : ∀ y ∈ K, ∀ z ∈ K, F y + inner ℝ (u y) (z - y) ≤ F z)
    (hsp : ∀ y ∈ K, s y • p y = y + u y) (hpos : 0 < s x)
    (hs : HasGradientAt (fun y => -s y) (p x) x)
    (hp : DifferentiableAt ℝ p x) (hu : DifferentiableAt ℝ u x) :
    let G := (fderiv ℝ p x).toLinearMap
    let T := (fderiv ℝ u x).toLinearMap
    let L := (fderiv ℝ (normal ∘ p) x).toLinearMap
    let B := (bend (p x)).toLinearMap
    let b := (s x * W (p x))⁻¹
    0 < b ∧ s x • (B * G) = 1 + B * T ∧
    L = (b * s x) • (B * G) ∧ Lower G L b ∧
    (b * s x) • B = (fderiv ℝ normal (p x)).toLinearMap := by
  intro G T L B b
  have hb : 0 < b := inv_pos.mpr (mul_pos hpos (W_pos _))
  have eqb : b * s x = (W (p x))⁻¹ := by
    unfold b
    rw [mul_inv_rev, mul_assoc, inv_mul_cancel₀ hpos.ne', mul_one]
  have he : s x • (B * G) = 1 + B * T := by
    apply LinearMap.ext
    intro v
    change s x • bend (p x) (fderiv ℝ p x v) = v + bend (p x) (fderiv ℝ u x v)
    have hsp' : ∀ᶠ y in 𝓝 x, s y • p y = y + u y :=
      Filter.Eventually.mono (mem_interior_iff_mem_nhds.mp hi) hsp
    rw [← map_smul, derivative_slope hsp' hs hp hu, map_add, bend_inverse]
  have hL : L = (b * s x) • (B * G) := by
    unfold L
    rw [((normal_deriv (p x)).comp x hp.hasFDerivAt).fderiv, eqb]
    rfl
  refine ⟨hb, he, hL, geometric_lower hpos hb.le (bend_symm _) (bend_nonneg _)
    (slope_deriv_nonneg hF hi hu.hasFDerivAt.hasFDerivWithinAt) he hL, ?_⟩
  rw [(normal_deriv (p x)).fderiv, eqb]
  rfl

end Crossing.Jacobian

