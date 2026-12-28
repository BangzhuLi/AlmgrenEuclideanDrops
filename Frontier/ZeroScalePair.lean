import Frontier.FullSourceForward
import Frontier.UnboundedPair

/-! Original McCann pair at scale zero from a single cyclic plan.
The second potential is the genuine conjugate on its effective domain.
Both Jacobian identities refer to the actual, unregularized maps. -/
open Set Filter MeasureTheory MeasureTheory.Measure OAI.WeakMTWTransport
open scoped NNReal
noncomputable section
namespace Crossing.Contact
open Crossing.Alex Crossing.Cycles Crossing.Jacobian
variable {n : ℕ} {K E : Set (Model.X n)} {u : Model.X n → Model.X n} {L : ℝ≥0}

/-- Conclusions only. None of the differential or transport identities
is assumed by the plan construction below. -/
structure ZeroScalePair (K E : Set (Model.X n)) (p : Model.X n → Model.X n)
    (φ : Model.X n → ℝ) (H U : Model.X n → Model.X n →L[ℝ] Model.X n) : Prop where
  convex : ConvexOn ℝ univ φ
  push : (volume.restrict K).map (gradient φ ∘ p) = volume.restrict E
  interior_target : ∀ᵐ y ∂volume.restrict E, y ∈ interior (dualDomain φ)
  backward : (volume.restrict E).map (gradient (dualValue φ)) = (volume.restrict K).map p
  left : ∀ᵐ x ∂volume.restrict K, gradient (dualValue φ) (gradient φ (p x)) = p x
  right : ∀ᵐ y ∂volume.restrict E, gradient φ (gradient (dualValue φ) y) = y
  forward_field : Measurable H
  forward_hessian : ∀ᵐ t ∂volume, HessianAt φ (H t) t
  inverse_field : Measurable U
  inverse_hessian : ∀ᵐ y ∂volume.restrict E, HessianAt (dualValue φ) (U y) y
  jacobians : ∀ᵐ x ∂volume.restrict K, ((H (p x)).comp (fderiv ℝ p x)).det = 1 ∧
    (U (gradient φ (p x))).comp ((H (p x)).comp (fderiv ℝ p x)) = fderiv ℝ p x

theorem zero_scale_pair_of_forward (hn : 1 ≤ n) (hk : Model.body K)
    (hu : Supports (envelope K) u K) (hl : LipschitzOnWith L u K)
    (he : MeasurableSet E) {φ : Model.X n → ℝ} (hφ : ConvexOn ℝ univ φ)
    (hpush : (volume.restrict K).map (gradient φ ∘ slope (envelope K) u 0) = volume.restrict E) :
    ∃ H U, ZeroScalePair K E (slope (envelope K) u 0) φ H U := by
  obtain ⟨hi,hp,ha,_,hg⟩ := interior_slope_geometry hn hk hu hl
  have hmap := (AEMeasurable.map_map_of_aemeasurable (gradient_measurable φ).aemeasurable
    hp).trans hpush
  have hb : volume.restrict E ≪ volume := restrict_le_self.absolutelyContinuous
  obtain ⟨hdom,⟨U,hU,hdU⟩,hback,hleft,hright⟩ := dualValue_pair volume ha hb hφ hmap
  obtain ⟨H,hH,hdH⟩ := ae_convex_hessian volume hφ
  have hl' := ae_of_ae_map hp hleft
  have hh := ae_of_ae_map hp (hdH.filter_mono ha.ae_le)
  exact ⟨H,U,hφ,hpush,hdom,hback,hl',hright,hH,hdH,hU,hdU,
    unbounded_paired_jacobian hk he hi hp (hg.mono fun _ h => ⟨h.1,h.2.1⟩)
      hh hdU hpush hl'⟩

theorem zero_scale_pair_of_plan (hn : 1 ≤ n) (hk : Model.body K)
    (hu : Supports (envelope K) u K) (hl : LipschitzOnWith L u K)
    (hc : StrictConvex ℝ K) (he : MeasurableSet E)
    {π : Measure (Model.X n × Model.X n)} {Γ : Set (Model.X n × Model.X n)}
    (h₁ : π.map Prod.fst = (volume.restrict K).map (slope (envelope K) u 0))
    (h₂ : π.map Prod.snd = volume.restrict E)
    (hcy : Cyclic Γ) (hπ : ∀ᵐ w ∂π, w ∈ Γ) :
    ∃ φ H U, ZeroScalePair K E (slope (envelope K) u 0) φ H U ∧
      (∀ w ∈ Γ, IsSubgradientOn φ univ w.1 w.2) ∧
      (∀ᵐ w ∂π, gradient φ w.1 = w.2) := by
  obtain ⟨φ,hφ,hs,hg,hpush⟩ := interior_slope_forward_of_plan hn hk hu hl hc h₁ h₂ hcy hπ
  obtain ⟨H,U,h⟩ := zero_scale_pair_of_forward hn hk hu hl he hφ hpush
  exact ⟨φ,H,U,h,hs,hg⟩

end Crossing.Contact
end
