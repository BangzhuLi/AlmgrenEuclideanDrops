module

public import OAI.Analysis.BiholderTransport.Contact.SubgradientDifferential
public import OAI.Analysis.BiholderTransport.Coordinates.Taylor

@[expose] public section

/-! The relative derivative is taken on the full differentiability set of f.
No neighbourhood of differentiability, continuity of a Hessian, or inverse
function theorem is required. -/
open Set Filter MeasureTheory OAI.WeakMTWTransport
open scoped Topology
noncomputable section
namespace Crossing.Alex

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] {f : X → ℝ} {x p : X} {A : X →L[ℝ] X}

theorem gradient_relative
    (hc : ConvexOn ℝ univ f)
    (hA : ∀ h k, inner ℝ (A h) k = inner ℝ h (A k))
    (hexp : HasQuadraticExpansion (fun h => f (x + h)) p A) :
    DifferentiableAt ℝ f x ∧ gradient f x = p ∧
      HasFDerivWithinAt (gradient f) A {z | DifferentiableAt ℝ f z} x := by
  have hfx : HasFDerivAt f (innerSL ℝ p) x := by
    have h := hexp.hasFDerivAt
    rw [hasFDerivAt_iff_isLittleO_nhds_zero] at h ⊢
    simpa only [add_zero, zero_add] using h
  have hgrad : gradient f x = p := by
    rw [gradient, hfx.fderiv]
    exact (InnerProductSpace.toDual ℝ X).symm_apply_apply p
  refine ⟨hfx.differentiableAt, hgrad, ?_⟩
  rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ, hδ, H⟩ := subgradient_uniform_differential hA hexp
    (R := 1) zero_lt_one ε hε
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Metric.ball_mem_nhds x hδ)] with z hz hdist
  have hs : IsSubgradientOn (fun h => f (x + h)) (Metric.ball 0 1)
      (z - x) (gradient f z) := by
    intro y _
    have h := ConvexProximal.gradient_subgradient hc
      (show DifferentiableAt ℝ f z from hz).hasFDerivAt (x + y) (mem_univ _)
    dsimp only
    rw [show x + (z - x) = z by abel, show y - (z - x) = x + y - z by abel]
    exact h
  rw [hgrad]
  exact H (z - x) (gradient f z) (by simpa [Metric.mem_ball, dist_eq_norm] using hdist) hs

end Crossing.Alex
