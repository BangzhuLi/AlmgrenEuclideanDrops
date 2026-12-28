import Frontier.SlopeHomeomorph
import Frontier.EffectiveHull
import Frontier.ZeroScalePair

/-! Inverse maps on the original source and target. -/
open Set Filter MeasureTheory MeasureTheory.Measure
open scoped Topology NNReal
noncomputable section
namespace Crossing.Contact
open Crossing.Alex Crossing.Jacobian
variable {n : ℕ} {K E : Set (Model.X n)} {u p T : Model.X n → Model.X n}
    {L C : ℝ≥0} {φ : Model.X n → ℝ} {H U : Model.X n → Model.X n →L[ℝ] Model.X n}

/-- The inverse slope recovers a measure-preserving inverse between
the two original bodies. Both identities hold on full measure sets. -/
theorem ZeroScalePair.inverse_maps (h : ZeroScalePair K E p φ H U) (hk : Model.body K)
    (hp : AEMeasurable p (volume.restrict K))
    (ht : LipschitzWith C T) (hi : LeftInvOn T p (interior K)) (hr : Function.RightInverse T p) :
    let Y := gradient φ ∘ p
    let X := T ∘ gradient (dualValue φ)
    (volume.restrict E).map X = volume.restrict K ∧
      (∀ᵐ x ∂volume.restrict K, X (Y x) = x) ∧
      (∀ᵐ y ∂volume.restrict E, Y (X y) = y) := by
  intro Y X
  have hm : ∀ᵐ x ∂volume.restrict K, x ∈ interior K := by
    rw [← interior_body_volume_eq hk]
    exact ae_restrict_mem isOpen_interior.measurableSet
  have hleft : ∀ᵐ x ∂volume.restrict K, X (Y x) = x := by
    filter_upwards [hm,h.left] with x hx h'
    exact (congrArg T h').trans (hi hx)
  refine ⟨?_,hleft,?_⟩
  · have hY : AEMeasurable Y (volume.restrict K) :=
      (gradient_measurable φ).comp_aemeasurable hp
    have hX : Measurable X := ht.continuous.measurable.comp (gradient_measurable _)
    rw [← h.push,AEMeasurable.map_map_of_aemeasurable hX.aemeasurable hY]
    exact (Measure.map_congr (show X ∘ Y =ᵐ[volume.restrict K] id from hleft)).trans Measure.map_id
  · filter_upwards [h.right] with y hy
    exact (congrArg (gradient φ) (hr _)).trans hy

theorem ZeroScalePair.support_hull (h : ZeroScalePair K E p φ H U) :
    let Ω := interior (convexHull ℝ (volume.restrict E).support)
    (∀ᵐ y ∂volume.restrict E, y ∈ Ω) ∧ Ω ⊆ interior (dualDomain φ) ∧
    ConvexOn ℝ Ω (dualValue φ) := by
  intro Ω
  have hsub := dualDomain_support_hull h.interior_target
  exact ⟨ae_inside_support_hull volume restrict_le_self.absolutelyContinuous,hsub,
    (dualValue_convex φ).subset (hsub.trans interior_subset) (convex_convexHull ℝ _).interior⟩

end Crossing.Contact
end
