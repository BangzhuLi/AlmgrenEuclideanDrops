module

public import Frontier.Hessian
public import OAI.Analysis.BiholderTransport.Volume.Measurable

@[expose] public section

open Set Filter MeasureTheory MeasureTheory.Measure OAI.WeakMTWTransport
noncomputable section
namespace Crossing.Alex

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [μ.IsAddHaarMeasure]

/-- The Borel field agrees almost everywhere with the Alexandrov second
expansion, is symmetric positive semidefinite and differentiates the
gradient relative to the differentiability set. -/
theorem ae_convex_hessian {f : X → ℝ} (hc : ConvexOn ℝ univ f) :
    ∃ H : X → X →L[ℝ] X, Measurable H ∧ ∀ᵐ x ∂μ, HessianAt f (H x) x := by
  refine borel_hessian hc ?_
  filter_upwards [ConvexProximal.ae_quadraticExpansion_convex_open isOpen_univ hc μ]
    with x hx
  exact hx (mem_univ x)

theorem differentiable_ac {ν : Measure X} (ha : ν ≪ μ)
    (f : X → ℝ) (hc : ConvexOn ℝ univ f) : ∀ᵐ x ∂ν, DifferentiableAt ℝ f x := by
  obtain ⟨_, _, h⟩ := ae_convex_hessian μ hc
  exact (h.filter_mono ha.ae_le).mono fun _ hx => hx.1

end Crossing.Alex
