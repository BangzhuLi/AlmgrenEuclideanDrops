import Frontier.FiniteInverse
import Frontier.RelativeUniqueness
import Frontier.ApproxInverse
import Frontier.GraphDeficit

/-! An inverse potential can be approximated by bounded-slope duals.
The Hessian at a paired point is taken on its differentiability set. -/
open Set Filter Metric MeasureTheory MeasureTheory.Measure
open scoped Topology ENNReal NNReal
noncomputable section
namespace Crossing.Contact
open Crossing.Alex Crossing.Jacobian
variable {n : ℕ} {E : Set (Model.X n)} {φ ψ : Model.X n → ℝ}
    {U : Model.X n → Model.X n →L[ℝ] Model.X n}

/-- Each bounded-slope potential can be tested on the original target,
with no restriction whatsoever on the diameter of that target. -/
theorem inverse_hessian_lipschitz (hn : 1 ≤ n)
    (he : Model.finitePerimeter E) (hv : volume E ≠ ⊤) {C : ℝ≥0}
    (hψ : ConvexOn ℝ univ ψ) (hl : LipschitzWith C ψ)
    (hU : ∀ᵐ y ∂volume.restrict E, HessianAt ψ (U y) y) :
    IntegrableOn (fun y => inverseCost (gradient ψ y) (U y)) E volume ∧
    (∀ᵐ y ∂volume.restrict E, 0 ≤ inverseCost (gradient ψ y) (U y)) ∧
    (∫ y in E, inverseCost (gradient ψ y) (U y)) ≤ (Model.perimeter E).toReal := by
  obtain ⟨u,hu⟩ := convex_gradient_sequence hψ hl
  exact inverse_perimeter_limit_finite hn he hv
    (q := fun j => gradient (u j)) (fun j => smooth_gradient_C1 (hu.1 j).1)
    (fun j => Eventually.of_forall fun y => by
      obtain ⟨hs,hpos⟩ := smooth_gradient_psd (hu.1 j).1 (hu.1 j).2.1 y
      exact ⟨hs,fun v => by rw [real_inner_comm]; exact hpos v⟩)
    (hU.mono fun y hy => hu.2 y (U y) hy)

/-- Restrict the conjugate to a ball of slopes. On the set of matched pairs
with inverse slope in this ball, both the gradient and its relative derivative
agree almost everywhere, even when that set has no interior. -/
theorem paired_inverse_cap (he : MeasurableSet E) (hφ : ConvexOn ℝ univ φ)
    (hpair : ∀ᵐ y ∂volume.restrict E, DifferentiableAt ℝ φ (gradient ψ y) ∧
      gradient φ (gradient ψ y) = y)
    (hU : ∀ᵐ y ∂volume.restrict E, HessianAt ψ (U y) y) (C : ℝ≥0) :
    ∃ (Ψ : Model.X n → ℝ) (V : Model.X n → Model.X n →L[ℝ] Model.X n),
      ConvexOn ℝ univ Ψ ∧ LipschitzWith C Ψ ∧
      (∀ᵐ y ∂volume.restrict E, HessianAt Ψ (V y) y) ∧
      (∀ᵐ y ∂volume.restrict E, ‖gradient ψ y‖ ≤ C → gradient Ψ y = gradient ψ y ∧ V y = U y) := by
  obtain ⟨Ψ,hΨ,hL,hg⟩ := restricted_conjugate (P := closedBall 0 (C : ℝ))
    hφ ⟨0,mem_closedBall_self C.coe_nonneg⟩ (fun _ hx => mem_closedBall_zero_iff.mp hx)
  obtain ⟨V,_,hV⟩ := ae_convex_hessian volume hΨ
  have hv : ∀ᵐ y ∂volume.restrict E, HessianAt Ψ (V y) y := ae_restrict_of_ae hV
  refine ⟨Ψ,V,hΨ,hL,hv,?_⟩
  obtain ⟨G,hG,_,hfull,hgood⟩ := core_of_ae he (hpair.and (hU.and hv))
  let D := G ∩ {y | ‖gradient ψ y‖ ≤ C}
  have hD : MeasurableSet D :=
    hG.inter (measurableSet_le (gradient_measurable ψ).norm measurable_const)
  have heq (y) (hy : y ∈ D) : gradient Ψ y = gradient ψ y := by
    obtain ⟨⟨hd,hi⟩,_,hv'⟩ := hgood y hy.1
    have hs := hg _ (mem_closedBall_zero_iff.mpr hy.2) hd
    rw [hi] at hs
    exact gradient_eq_of_support hv'.1 hs
  have hge : ∀ᵐ y ∂volume.restrict E, y ∈ G := by
    rw [← restrict_congr_set hfull]
    exact ae_restrict_mem hG
  have hh (y) (hy : y ∈ D) : HasFDerivWithinAt (gradient Ψ) (V y) D y :=
    (hgood y hy.1).2.2.2.1.mono (fun z hz => (hgood z hz.1).2.2.1)
  have hh' (y) (hy : y ∈ D) : HasFDerivWithinAt (gradient Ψ) (U y) D y := by
    have h : HasFDerivWithinAt (gradient ψ) (U y) D y :=
      (hgood y hy.1).2.1.2.1.mono (fun z hz => (hgood z hz.1).2.1.1)
    exact h.congr (fun _ hz => heq _ hz) (heq y hy)
  have hu := ae_equal_relative_derivatives volume hD hh hh'
  filter_upwards [hge,ae_restrict_of_ae ((ae_restrict_iff' hD).mp hu)] with y hy huni
  intro hb
  have hd : y ∈ D := ⟨hy,hb⟩
  exact ⟨heq y hd,huni hd⟩

end Crossing.Contact
end
