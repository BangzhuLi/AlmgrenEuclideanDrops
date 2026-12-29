module

public import Frontier.ContactUpper
public import Frontier.PerimeterTest

@[expose] public section

/-! Trace of the derivative of a locally unit normal field. -/
open Filter
open scoped Topology
namespace Crossing.Contact

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  {N : X → X} {y : X}

/-- Differentiating the locally constant squared norm shows that every image
vector under the derivative lies in the tangent hyperplane. -/
theorem unit_derivative_tangent {D : X →L[ℝ] X} (hd : HasFDerivAt N D y)
    (hu : ∀ᶠ z in 𝓝 y, ‖N z‖ = 1) (v : X) : inner ℝ (N y) (D v) = 0 := by
  have he : (fun _ : X => (1 : ℝ)) =ᶠ[𝓝 y] fun z => ‖N z‖ ^ 2 := by
    filter_upwards [hu] with z hz
    rw [hz, one_pow]
  have hz := (hd.norm_sq.congr_of_eventuallyEq he).unique
    (hasFDerivAt_const (𝕜 := ℝ) (1 : ℝ) y)
  rw [two_smul] at hz
  have hv : inner ℝ (N y) (D v) + inner ℝ (N y) (D v) = 0 := DFunLike.congr_fun hz v
  linarith only [hv]

/-- The trace correction vanishes because the image of the derivative is
tangent. No assumption on the normal derivative as a vector is needed. -/
theorem trace_unit_projection [FiniteDimensional ℝ X]
    (hd : DifferentiableAt ℝ N y) (hu : ∀ᶠ z in 𝓝 y, ‖N z‖ = 1) :
    LinearMap.trace ℝ X ((fderiv ℝ N y).toLinearMap * P (N y)) =
      LinearMap.trace ℝ X (fderiv ℝ N y).toLinearMap := by
  rw [trace_P, q]
  change _ - inner ℝ (N y) (fderiv ℝ N y (N y)) = _
  rw [unit_derivative_tangent hd.hasFDerivAt hu, sub_zero]

variable {n : ℕ}

/-- The Euclidean divergence used in the stationary equation equals the
projected trace used in the boundary atlas. -/
theorem trace_unit_eq_divField {V : Model.X n → Model.X n} {x : Model.X n}
    (hd : DifferentiableAt ℝ V x) (hu : ∀ᶠ z in 𝓝 x, ‖V z‖ = 1) :
    LinearMap.trace ℝ (Model.X n) ((fderiv ℝ V x).toLinearMap * P (V x)) =
      Model.divField V x := by
  rw [divField_eq_traceDiv]
  exact trace_unit_projection hd hu

/-- A local regular level function supplies the hypotheses on its normalized
gradient. There is no regularity condition away from the chosen point. -/
theorem normalized_level_regular {φ : Model.X n → ℝ} {x : Model.X n}
    (hφ : ContDiffAt ℝ 2 φ x) (hne : gradient φ x ≠ 0) :
    DifferentiableAt ℝ (Model.normal φ) x ∧ (∀ᶠ z in 𝓝 x, ‖Model.normal φ z‖ = 1) := by
  have hd : ContDiffAt ℝ 1 (fderiv ℝ φ) x := hφ.fderiv_right le_rfl
  have hg : DifferentiableAt ℝ (gradient φ) x := by
    let T := (InnerProductSpace.toDual ℝ (Model.X n)).symm
    exact (T.toContinuousLinearEquiv.contDiff.contDiffAt.comp x hd).differentiableAt one_ne_zero
  refine ⟨((hg.norm ℝ hne).inv (norm_ne_zero_iff.mpr hne)).smul hg, ?_⟩
  filter_upwards [hg.continuousAt.eventually_ne hne] with z hz
  rw [Model.normal, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]

/-- The trace identity for the local defining function in `Model.stationary`. -/
theorem trace_normal_eq_divField {φ : Model.X n → ℝ} {x : Model.X n}
    (hφ : ContDiffAt ℝ 2 φ x) (hne : gradient φ x ≠ 0) :
    LinearMap.trace ℝ (Model.X n)
      ((fderiv ℝ (Model.normal φ) x).toLinearMap * P (Model.normal φ x)) =
      Model.divField (Model.normal φ) x := by
  obtain ⟨hd,hu⟩ := normalized_level_regular hφ hne
  exact trace_unit_eq_divField hd hu

end Crossing.Contact
