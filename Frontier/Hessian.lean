module

public import Frontier.Local
public import Frontier.Positive
public import Frontier.Transport
public import Mathlib.Analysis.Calculus.FDeriv.Measurable

@[expose] public section

/-! Borel representatives for the two Alexandrov fields. -/
open Set Filter MeasureTheory MeasureTheory.Measure OAI.WeakMTWTransport
noncomputable section
namespace Crossing.Alex
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] {f : X → ℝ}

/-- At differentiability points there is just one subgradient. -/
theorem gradient_eq_of_support {x v : X} (hd : DifferentiableAt ℝ f x)
    (hs : IsSubgradientOn f univ x v) : gradient f x = v := by
  exact (ConvexProximal.subgradient_eq_gradient hd.hasFDerivAt hs).symm

def HessianAt (f : X → ℝ) (A : X →L[ℝ] X) (x : X) : Prop :=
  DifferentiableAt ℝ f x ∧
  HasFDerivWithinAt (gradient f) A {z | DifferentiableAt ℝ f z} x ∧
  (∀ v : X, 0 ≤ inner ℝ v (A v)) ∧
  (∀ h k, inner ℝ (A h) k = inner ℝ h (A k)) ∧
  HasQuadraticExpansion (fun h => f (x + h)) (gradient f x) A

variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [μ.IsAddHaarMeasure]

theorem gradient_measurable (f : X → ℝ) : Measurable (gradient f) :=
  (InnerProductSpace.toDual ℝ X).symm.continuous.measurable.comp (measurable_fderiv ℝ f)

/-- Pick a single everywhere-defined, Borel measurable operator field,
keeping both the expansion and the derivative on the differentiability set. -/
theorem borel_hessian (hc : ConvexOn ℝ univ f)
    (ha : ∀ᵐ x ∂μ, ∃ v : X, ∃ A : X →L[ℝ] X,
      (∀ h k, inner ℝ (A h) k = inner ℝ h (A k)) ∧
      HasQuadraticExpansion (fun h => f (x + h)) v A) :
    ∃ H : X → X →L[ℝ] X, Measurable H ∧ ∀ᵐ x ∂μ, HessianAt f (H x) x := by
  classical
  have hp : ∀ᵐ x ∂μ, ∃ A, HessianAt f A x := by
    filter_upwards [ha] with x hx
    obtain ⟨v, A, hA, h⟩ := hx
    obtain ⟨hd, rfl, hr⟩ := gradient_relative hc hA h
    exact ⟨A, hd, hr, quadratic_nonneg hc h, hA, h⟩
  let H := fun x => if h : ∃ A, HessianAt f A x then h.choose else 0
  have hh : ∀ᵐ x ∂μ, HessianAt f (H x) x := by
    filter_upwards [hp] with x hx
    simpa only [H, dite_eq_left hx] using hx.choose_spec
  obtain ⟨S, hS, _, hfull, good⟩ := Crossing.Jacobian.core_of_ae
    (μ := μ) (P := fun x => HessianAt f (H x) x) MeasurableSet.univ
    (by simpa only [restrict_univ] using hh)
  have hsub : S ⊆ {z | DifferentiableAt ℝ f z} := fun x hx => (good x hx).1
  have hm : AEMeasurable H (μ.restrict S) :=
    aemeasurable_fderivWithin μ hS (fun x hx => (good x hx).2.1.mono hsub)
  rw [restrict_congr_set hfull, restrict_univ] at hm
  refine ⟨hm.mk H, hm.measurable_mk, ?_⟩
  filter_upwards [hh, hm.ae_eq_mk] with x hx he
  rwa [← he]

end Crossing.Alex
