import Frontier.OriginalTransport

/-! Common Borel full-measure sets for the paired maps in Paper I §4. -/
open Set Filter MeasureTheory MeasureTheory.Measure
noncomputable section
namespace Crossing.Contact
open Crossing.Alex Crossing.Jacobian
variable {n : ℕ} {K E : Set (Model.X n)} {p T : Model.X n → Model.X n}
    {φ : Model.X n → ℝ} {H U : Model.X n → Model.X n →L[ℝ] Model.X n}

theorem OriginalTransport.borel_cores (h : OriginalTransport K E p T φ H U)
    (hk : Model.body K) (he : MeasurableSet E) (hp : AEMeasurable p (volume.restrict K)) :
    let Y := gradient φ ∘ p
    let X := T ∘ gradient (dualValue φ)
    let Ω := interior (convexHull ℝ (volume.restrict E).support)
    let M := fun x => (H (p x)).comp (fderiv ℝ p x)
    let N := fun x => (fderiv ℝ T (p x)).comp (U (Y x))
    ∃ S : Set (Model.X n), MeasurableSet S ∧ S ⊆ interior K ∧
      (∀ᵐ x ∂volume.restrict K, x ∈ S) ∧
      MeasurableSet (Y '' S) ∧ Y '' S ⊆ E ∩ Ω ∧
      (∀ᵐ y ∂volume.restrict E, y ∈ Y '' S) ∧
      LeftInvOn X Y S ∧ RightInvOn X Y (Y '' S) ∧
      ∀ x ∈ S, HasFDerivWithinAt Y (M x) S x ∧
        HasFDerivWithinAt X (N x) (Y '' S) (Y x) ∧
        (N x).comp (M x) = ContinuousLinearMap.id ℝ _ ∧
        (M x).det = 1 ∧ (N x).det = 1 ∧ PairedFrameAt p T φ H U x := by
  intro Y X Ω M N
  have hY : AEMeasurable Y (volume.restrict K) :=
    (gradient_measurable φ).comp_aemeasurable hp
  have hm : ∀ᵐ x ∂volume.restrict K, x ∈ interior K := by
    rw [← interior_body_volume_eq hk]
    exact ae_restrict_mem isOpen_interior.measurableSet
  have hE : ∀ᵐ y ∂volume.restrict E, y ∈ E ∩ Ω :=
    (ae_restrict_mem he).and h.target_hull
  rw [← h.push] at hE
  have h₀ := hm.and ((ae_of_ae_map hY hE).and (h.source_identity.and h.source_derivatives))
  obtain ⟨S,hS,_,hfull,hgood⟩ := core_of_ae hk.1.measurableSet h₀
  have hmem : ∀ᵐ x ∂volume.restrict K, x ∈ S := by
    rw [← restrict_congr_set hfull]
    exact ae_restrict_mem hS
  have hleft : LeftInvOn X Y S := fun _ hx => (hgood _ hx).2.2.1
  have hd : ∀ x ∈ S, PairedDerivativeAt p T φ H U x := fun _ hx => (hgood _ hx).2.2.2.1
  have hDY : ∀ x ∈ S, HasFDerivWithinAt Y (M x) S x :=
    fun x hx => (hd x hx).2.2.1.mono (fun z hz => (hd z hz).1)
  have hSY := measurable_image_of_fderivWithin (f' := M) hS hDY hleft.injOn
  refine ⟨S,hS,fun _ hx => (hgood _ hx).1,hmem,hSY,?_,?_,hleft,?_,?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact (hgood x hx).2.1
  · rw [← h.push]
    apply (ae_map_iff hY hSY).mpr
    exact hmem.mono fun x hx => mem_image_of_mem Y hx
  · rintro _ ⟨x,hx,rfl⟩
    exact congrArg Y (hleft hx)
  · intro x hx
    obtain ⟨_,_,_,hDX,_,hNM,hM,hN⟩ := hd x hx
    refine ⟨hDY x hx,hDX.mono ?_,hNM,hM,hN,(hgood x hx).2.2.2.2⟩
    rintro _ ⟨z,hz,rfl⟩
    exact (hd z hz).2.1

end Crossing.Contact
end
