import Frontier.PairedInverseCap

/-! The inverse loss of §4 with the actual target Hessian. Capping
is confined to the proof. Neither slope is bounded in the result. -/
open Set Filter Metric MeasureTheory MeasureTheory.Measure
open scoped Topology ENNReal NNReal
noncomputable section
namespace Crossing.Contact
open Crossing.Alex Crossing.Jacobian
variable {n : ℕ} {E : Set (Model.X n)} {φ ψ : Model.X n → ℝ}
    {U : Model.X n → Model.X n →L[ℝ] Model.X n}

/-- The inverse density is integrable, nonnegative and bounded in mass
by the perimeter, at the true (uncapped) paired inverse differential. -/
theorem paired_inverse_perimeter (hn : 1 ≤ n)
    (he : Model.finitePerimeter E) (hv : volume E ≠ ⊤) (hφ : ConvexOn ℝ univ φ)
    (hpair : ∀ᵐ y ∂volume.restrict E, DifferentiableAt ℝ φ (gradient ψ y) ∧
      gradient φ (gradient ψ y) = y)
    (hU : ∀ᵐ y ∂volume.restrict E, HessianAt ψ (U y) y) :
    IntegrableOn (fun y => inverseCost (gradient ψ y) (U y)) E volume ∧
    (∀ᵐ y ∂volume.restrict E, 0 ≤ inverseCost (gradient ψ y) (U y)) ∧
    0 ≤ inverseLoss E ψ U := by
  choose Ψ V hΨ hL hH hsame using fun j : ℕ => paired_inverse_cap he.1 hφ hpair hU j
  have ha (j) := inverse_hessian_lipschitz hn he hv (hΨ j) (hL j) (hH j)
  unfold inverseLoss
  rw [sub_nonneg]
  refine integral_limit_le_of_nonneg
    (F := fun j y => inverseCost (gradient (Ψ j) y) (V j y))
    (fun j => (ha j).1) (fun j => (ha j).2.1) (fun j => (ha j).2.2) ?_
  filter_upwards [ae_all_iff.mpr hsame] with y hy
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ‖gradient ψ y‖)]
    with j hj
  obtain ⟨h₁,h₂⟩ := hy j (by simpa only [NNReal.coe_natCast] using hj)
  rw [h₁,h₂]

end Crossing.Contact
end
