module

public import Frontier.AlignedLimit
public import Frontier.BVRecenter

@[expose] public section

/-! The preliminary translation and the residual atom give a single shift. -/
open Set Filter Metric MeasureTheory MeasureTheory.Measure
open scoped ENNReal Topology
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K : Set (Model.X n)}
  {S E : ℕ → Set (Model.X n)} {Y : ℕ → Model.X n → Model.X n}
  {b : ℕ → Model.X n} {a : Model.X n}

theorem DisplacementProductLimit.center
    (h : DisplacementProductLimit S (fun j x => Y j x - b j) atTop K a) :
    DisplacementProductLimit S (fun j x => Y j x - (a+b j)) atTop K 0 := by
  intro f g hf hfc hg hgc
  have hh := h f (fun z => g (z + -a)) hf hfc (hg.comp (continuous_id.add continuous_const))
    (hgc.comp_homeomorph (Homeomorph.addRight (-a)))
  have he (j : ℕ) (x : Model.X n) : Y j x - b j - x + -a = Y j x - (a+b j) - x := by abel
  simpa only [he,add_neg_cancel] using hh

theorem DisplacementProductLimit.centered_targets
    (h : DisplacementProductLimit S (fun j x => Y j x - b j) atTop K 0)
    (hn : 1 ≤ n) (hk : Model.body K)
    (he : ∀ j, MeasurableSet (E j)) (hv : ∀ j, volume (E j) = volume K)
    (ht : ∀ j, AEMeasurable (Y j) (volume.restrict (S j)))
    (hp : ∀ j, (volume.restrict (S j)).map (Y j) = volume.restrict (E j)) :
    Tendsto (fun j => volume (symmDiff ((fun x => x + -b j) '' E j) K)) atTop (𝓝 0) := by
  let D := fun j => (fun x => x + -b j) '' E j
  have hd (j) : MeasurableSet (D j) :=
    (MeasurableEquiv.addRight (-b j)).measurableEmbedding.measurableSet_image' (he j)
  have hv' (j) : volume (D j) = volume K := (volume_translated (he j) _).trans (hv j)
  have hp' (j) : (volume.restrict (S j)).map (fun x => Y j x - b j) =
      volume.restrict (D j) := by
    have hq : Measurable (fun x => x + -b j) := measurable_id.add_const _
    exact (AEMeasurable.map_map_of_aemeasurable hq.aemeasurable (ht j)).symm.trans
      (by rw [hp j]; exact volume_restrict_translation (he j) _)
  simpa only [add_zero,image_id',D] using h.target_tendsto hn hk hd hv'
    (fun j => (ht j).sub aemeasurable_const) hp'

end Crossing.Contact
end
