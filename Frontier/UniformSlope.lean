module

public import Frontier.Envelope
public import Frontier.DCoordinate
public import Frontier.Model
public import Frontier.Normal

@[expose] public section

/-! Quantitative lower bounds for the interior slope coordinates, uniform over
all source bodies in a fixed ball and all regularizations 0 < δ ≤ 1. -/
open Set Metric
open scoped NNReal
noncomputable section

namespace Crossing.Jacobian
open Crossing.Contact
variable {n : ℕ} {S : Set (Model.X n)} {u : Model.X n → Model.X n}
    {x y : Model.X n} {δ R B : ℝ} {L : ℝ≥0}

/-- The constant lower obstacle −R²/2 gives an upper bound for the height. -/
theorem envelope_height_upper (hS : Model.body S) (hR : S ⊆ closedBall 0 R)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hx : x ∈ S) :
    height (envelope S) δ x ≤ Real.sqrt (1 + R^2) := by
  have hf : -(R^2) / 2 ≤ envelope S x := by
    refine envelope_greatest hS.1 (convexOn_const (-(R^2) / 2) hS.2.1) ?_ hx
    intro z hz
    have hzR := hR hz
    rw [mem_closedBall, dist_zero_right] at hzR
    nlinarith [norm_nonneg z]
  exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ‖x‖])

theorem envelope_height_positive (hS : Model.body S)
    (hδ : 0 < δ) (hx : x ∈ S) : 0 < height (envelope S) δ x :=
  Real.sqrt_pos.mpr (by nlinarith [envelope_le hS.1 x hx])

private theorem uniform_roof (hS : Model.body S) (hR : S ⊆ closedBall 0 R)
    (hu : Supports (envelope S) u S) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    let s := height (envelope S) δ
    let p := slope (envelope S) u δ
    let c := (Real.sqrt (1 + R^2))⁻¹
    Supports (fun z => -s z - c / 2 * ‖z‖^2) (fun z => p z - c • z) S := by
  intro s p c
  have hs (z : Model.X n) (hz : z ∈ S) : 0 < s z := envelope_height_positive hS hδ hz
  refine roof_support (δ := δ) (ε := c) (p := p) hu ?_ hs ?_ ?_
  · intro z hz
    exact Real.sq_sqrt (by nlinarith [envelope_le hS.1 z hz])
  · intro z hz
    unfold c
    rw [inv_mul_le_iff₀ (by positivity : 0 < Real.sqrt (1 + R^2)), mul_one]
    exact envelope_height_upper hS hR hδ hδ1 hz
  · intro z hz
    exact smul_inv_smul₀ (hs z hz).ne' _

/-- Only the radius controls the lower modulus. No upper Lipschitz
constant or differentiability assumption is needed. -/
theorem envelope_slope_strong (hS : Model.body S) (hR : S ⊆ closedBall 0 R)
    (hu : Supports (envelope S) u S) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hx : x ∈ S) (hy : y ∈ S) :
    let p := slope (envelope S) u δ
    (Real.sqrt (1 + R^2))⁻¹ * ‖x - y‖^2 ≤ inner ℝ (p x - p y) (x - y) := by
  have h := slope_monotone (uniform_roof hS hR hu hδ hδ1) hx hy
  rw [sub_sub_sub_comm, ← smul_sub, inner_sub_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq] at h
  exact sub_nonneg.mp h

theorem envelope_slope_antilipschitz (hS : Model.body S) (hR : S ⊆ closedBall 0 R)
    (hu : Supports (envelope S) u S) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    AntilipschitzWith (Real.toNNReal (Real.sqrt (1 + R^2)))
      (fun x : S => slope (envelope S) u δ x) := by
  simpa only [inv_inv, sub_add_cancel] using
    slope_antilipschitz (uniform_roof hS hR hu hδ hδ1)
      (by positivity : 0 < (Real.sqrt (1 + R^2))⁻¹)

/-- The weight is positive uniformly on all points with bounded slope,
including the boundary. -/
theorem envelope_weight_lower (hS : Model.body S) (hR : S ⊆ closedBall 0 R)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hx : x ∈ S)
    (hB : ‖slope (envelope S) u δ x‖ ≤ B) :
    let c := (Real.sqrt (1 + R^2) * Real.sqrt (1 + B^2))⁻¹
    0 < c ∧ c ≤ (height (envelope S) δ x * W (slope (envelope S) u δ x))⁻¹ := by
  refine ⟨by positivity, inv_anti₀ (mul_pos (envelope_height_positive hS hδ hx)
    (W_pos _)) ?_⟩
  refine mul_le_mul (envelope_height_upper hS hR hδ hδ1 hx) (Real.sqrt_le_sqrt ?_)
    (W_pos _).le (Real.sqrt_nonneg _)
  nlinarith [norm_nonneg (slope (envelope S) u δ x)]

/-- Interior derivative of the negative roof, a first-order fact.
The slope itself need not be differentiable everywhere. -/
theorem envelope_slope_gradient (hS : Model.body S)
    (hu : Supports (envelope S) u S) (hl : LipschitzOnWith L u S)
    (hδ : 0 < δ) (hx : x ∈ interior S) :
    HasGradientAt (fun y => -height (envelope S) δ y) (slope (envelope S) u δ x) x := by
  obtain ⟨hsq, hs, hp, _, _, _, _, _, _, hpl⟩ :=
    coordinate_bounds hS.1 hδ (envelope_le hS.1) hu hl
  exact gradient_neg_height hu hsq (fun z hz => hδ.trans_le (hs z hz))
    hp hpl.continuousOn x hx

/-- A pointwise derivative of the support field suffices to differentiate
the regularized source map. -/
theorem envelope_slope_differentiable (hS : Model.body S)
    (hu : Supports (envelope S) u S) (hl : LipschitzOnWith L u S)
    (hδ : 0 < δ) (hx : x ∈ interior S) (hd : DifferentiableAt ℝ u x) :
    DifferentiableAt ℝ (slope (envelope S) u δ) x := by
  have hs : DifferentiableAt ℝ (height (envelope S) δ) x := by
    simpa only [Pi.neg_def, neg_neg] using
      (envelope_slope_gradient hS hu hl hδ hx).differentiableAt.neg
  exact (hs.inv (envelope_height_positive hS hδ (interior_subset hx)).ne').smul
    (differentiableAt_id.add hd)

/-- Pointwise lower bound on the quadratic form of the derivative, with
the same constant as the two-point estimate. -/
theorem envelope_slope_deriv_lower (hS : Model.body S) (hR : S ⊆ closedBall 0 R)
    (hu : Supports (envelope S) u S) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hx : x ∈ interior S) (hd : DifferentiableAt ℝ (slope (envelope S) u δ) x)
    (v : Model.X n) :
    (Real.sqrt (1 + R^2))⁻¹ * ‖v‖^2 ≤
      inner ℝ (fderiv ℝ (slope (envelope S) u δ) x v) v := by
  let c := (Real.sqrt (1 + R^2))⁻¹
  have dh := hd.hasFDerivAt.hasFDerivWithinAt (s := S) |>.sub
    ((hasFDerivWithinAt_id (𝕜 := ℝ) x S).const_smul c)
  have h := slope_deriv_nonneg (uniform_roof hS hR hu hδ hδ1) hx dh v
  change 0 ≤ inner ℝ (fderiv ℝ (slope (envelope S) u δ) x v - c • v) v at h
  rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq] at h
  exact sub_nonneg.mp h

/-- A coercive endomorphism has a uniformly bounded inverse. The
assumption does not include a spectral decomposition or a chosen inverse. -/
theorem inverse_bound_of_quadratic_form {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] {G : Module.End ℝ X} {A : ℝ}
    (hA : 0 < A) (hG : ∀ v : X, A⁻¹ * ‖v‖^2 ≤ inner ℝ (G v) v) :
    IsUnit G ∧ ‖LinearMap.toContinuousLinearMap (Ring.inverse G)‖ ≤ A := by
  have hnorm (v : X) : ‖v‖ ≤ A * ‖G v‖ := by
    by_cases hv : v = 0
    · simp [hv]
    have h := (hG v).trans (real_inner_le_norm (G v) v)
    rw [sq, ← mul_assoc] at h
    exact (inv_mul_le_iff₀ hA).mp
      ((mul_le_mul_iff_left₀ (norm_pos_iff.mpr hv)).mp h)
  have hu : IsUnit G := by
    rw [LinearMap.isUnit_iff_ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    simpa only [hv, norm_zero, mul_zero, norm_le_zero_iff] using hnorm v
  refine ⟨hu, ContinuousLinearMap.opNorm_le_bound _ hA.le ?_⟩
  intro v
  have h := hnorm (Ring.inverse G v)
  rw [← Module.End.mul_apply, Ring.mul_inverse_cancel G hu] at h
  exact h

/-- In particular this supplies the operator norm estimate in inverse
transport, with a common radius for every approximating body. -/
theorem envelope_slope_inverse_bound (hS : Model.body S) (hR : S ⊆ closedBall 0 R)
    (hu : Supports (envelope S) u S) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hx : x ∈ interior S) (hd : DifferentiableAt ℝ (slope (envelope S) u δ) x) :
    let G := (fderiv ℝ (slope (envelope S) u δ) x).toLinearMap
    IsUnit G ∧ ‖LinearMap.toContinuousLinearMap (Ring.inverse G)‖ ≤ Real.sqrt (1 + R^2) :=
  inverse_bound_of_quadratic_form (by positivity)
    (envelope_slope_deriv_lower hS hR hu hδ hδ1 hx hd)

end Crossing.Jacobian
