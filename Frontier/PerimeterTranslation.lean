module

public import Frontier.Model
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.Analysis.Calculus.ContDiff.Operations

@[expose] public section

open Set MeasureTheory
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K : Set (Model.X n)}

/-- Translation transports the restricted measure. -/
theorem volume_restrict_translation (hk : MeasurableSet K) (a : Model.X n) :
    (volume.restrict K).map (fun x => x + a) =
      volume.restrict ((fun x => x + a) '' K) := by
  have he : MeasurableEmbedding (fun x => x + a) :=
    (MeasurableEquiv.addRight a).measurableEmbedding
  have h := ((measurePreserving_add_right volume a).restrict_preimage
    (he.measurableSet_image' hk)).map_eq
  rwa [preimage_image_eq _ he.injective] at h

private theorem perimeter_translation_le (K : Set (Model.X n)) (a : Model.X n) :
    Model.perimeter ((fun x => x + a) '' K) ≤ Model.perimeter K := by
  unfold Model.perimeter Model.perimeterIn
  refine iSup_le fun Z => iSup_le fun hz => ?_
  have ht : Model.test (fun x => Z (x + a)) univ :=
    ⟨hz.1.comp (contDiff_id.add contDiff_const),
      hz.2.1.comp_homeomorph (Homeomorph.addRight a), subset_univ _, fun x => hz.2.2.2 _⟩
  have he : MeasurableEmbedding (fun x => x + a) :=
    (MeasurableEquiv.addRight a).measurableEmbedding
  refine le_iSup_of_le (fun x => Z (x + a)) (le_iSup_of_le ht ?_)
  rw [(measurePreserving_add_right volume a).setIntegral_image_emb he]
  simp only [Model.divField, fderiv_comp_add_right, le_refl]

/-- Translation invariance of the variational perimeter, including
the infinite-perimeter case. No regularity of the set is required. -/
theorem perimeter_translation (K : Set (Model.X n)) (a : Model.X n) :
    Model.perimeter ((fun x => x + a) '' K) = Model.perimeter K := by
  refine le_antisymm (perimeter_translation_le K a) ?_
  simpa only [image_image, add_neg_cancel_right, image_id'] using
    perimeter_translation_le ((fun x => x + a) '' K) (-a)

end Crossing.Contact
end
