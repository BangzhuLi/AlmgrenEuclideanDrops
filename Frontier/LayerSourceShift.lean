import Frontier.ReducedExact
import Frontier.InnerTransport
import Frontier.PlanDisplacement

/-! Paper I v3.1, Corollary 11.2. Shift the source marginal and subtract the
same vector from the alignment. Optimality concerns the alignment only. -/
open Set Filter Metric MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace Crossing.Contact
open Alignment
variable {n : ℕ} {E K : Set (Model.X n)} {a t : Model.X n}
  {π : Measure (Model.X n × Model.X n)}

def layerSourceShift (a : Model.X n) (z : Model.X n × Model.X n) : Model.X n × Model.X n :=
  (z.1+a,z.2)

theorem measurable_layerSourceShift (a : Model.X n) : Measurable (layerSourceShift a) :=
  (measurable_fst.add_const a).prodMk measurable_snd

theorem layerSourceShift_coupling (hk : MeasurableSet K) (hπ : Model.coupling K E π)
    (a : Model.X n) :
    Model.coupling ((fun x => x+a) '' K) E (π.map (layerSourceShift a)) := by
  let _ := hπ.1
  refine ⟨inferInstance,?_,?_⟩
  · rw [Measure.map_map measurable_fst (measurable_layerSourceShift _)]
    change π.map ((fun x => x+a) ∘ Prod.fst) = _
    have hm : Measurable (fun x => x+a) := measurable_id.add_const a
    rw [← Measure.map_map hm measurable_fst,hπ.2.1,volume_restrict_translation hk]
  rw [Measure.map_map measurable_snd (measurable_layerSourceShift _)]
  exact hπ.2.2

theorem layerSourceShift_cost (π : Measure (Model.X n × Model.X n)) (a t : Model.X n) :
    planCost (π.map (layerSourceShift a)) (t-a) = planCost π t := by
  have h : Continuous (fun z : Model.X n × Model.X n => min 1 (‖z.2-z.1-(t-a)‖ ^ 2)) := by
    fun_prop
  unfold planCost
  rw [integral_map (measurable_layerSourceShift a).aemeasurable h.aestronglyMeasurable]
  apply integral_congr_ae
  refine ae_of_all _ fun z => ?_
  dsimp only [layerSourceShift]
  rw [show z.2-(z.1+a)-(t-a) = z.2-z.1-t by abel]

theorem layerSourceShift_min (ht : ∀ z, planCost π t ≤ planCost π z) (a : Model.X n) :
    ∀ z, planCost (π.map (layerSourceShift a)) (t-a) ≤ planCost (π.map (layerSourceShift a)) z := by
  intro z
  have hz := layerSourceShift_cost π a (z+a)
  rw [add_sub_cancel_right] at hz
  rw [layerSourceShift_cost,hz]
  exact ht _

theorem layer_reducedSurface_add (hn : 1 ≤ n) (he : Model.finitePerimeter E)
    (hv : volume E ≠ ⊤) (a : Model.X n) :
    (reducedSurface E).map (fun y => y+a) = reducedSurface ((fun y => y+a) '' E) := by
  have hμ : IsPerimeterMeasure E (reducedSurface E) := by
    rw [← perimeter_eq_reducedSurface hn he hv]
    exact (perimeterMeasure_normal hn he hv).localMass
  obtain ⟨hf,hv'⟩ := recenter_finite_for_layer hn he hv (-a)
  have ht := hμ.recenter (-a)
  simp only [sub_neg_eq_add] at hf hv' ht
  rw [← perimeter_eq_reducedSurface hn hf hv',ht.canonical hf]

theorem layer_recenter_add (E : Set (Model.X n)) (t a : Model.X n) :
    (fun y => y-(t-a)) '' E = (fun y => y+a) '' ((fun y => y-t) '' E) := by
  rw [image_image]
  exact congrArg (fun f : Model.X n → Model.X n => f '' E)
    (funext fun y => show y-(t-a) = y-t+a by abel)

theorem layer_infDist_add (K : Set (Model.X n)) (a y : Model.X n) :
    infDist (y+a) (frontier ((fun x => x+a) '' K)) = infDist y (frontier K) := by
  have h : (fun x => x+a) '' frontier K = frontier ((fun x => x+a) '' K) :=
    (Homeomorph.addRight a).image_frontier K
  rw [← h]
  have hi : Isometry (fun x => x+a) := by
    apply Isometry.of_dist_eq
    intros
    exact dist_add_right _ _ _
  exact infDist_image hi

/-- Separate identities for the three geometric terms, with no adjustment to C. -/
theorem layer_set_add (hn : 1 ≤ n) (hk : MeasurableSet K)
    (he : Model.finitePerimeter E) (hv : volume E ≠ ⊤) (a : Model.X n) :
    let K' := (fun x => x+a) '' K
    let E' := (fun x => x+a) '' E
    volume.real (symmDiff E' K') = volume.real (symmDiff E K) ∧
    (∫ y, (min 1 (infDist y (frontier K')))^2 ∂reducedSurface E') =
      (∫ y, (min 1 (infDist y (frontier K)))^2 ∂reducedSurface E) ∧
    (∫ y in symmDiff E' K', min 1 (infDist y (frontier K'))) =
      ∫ y in symmDiff E K, min 1 (infDist y (frontier K)) := by
  dsimp only
  have hinj : Function.Injective (fun y => y+a) := add_left_injective a
  rw [← image_symmDiff hinj]
  have hm : Measurable (fun y => y+a) := measurable_id.add_const a
  have hvol := volume_restrict_translation (he.1.symmDiff hk) a
  have hw : Continuous (fun y => min 1 (infDist y (frontier ((fun x => x+a) '' K)))) :=
    continuous_const.min (continuous_infDist_pt _)
  have hw2 : Continuous (fun y => (min 1 (infDist y (frontier ((fun x => x+a) '' K))))^2) := hw.pow 2
  refine ⟨?_,?_,?_⟩
  · have h := congrArg (fun μ : Measure (Model.X n) => μ univ) hvol
    change ((volume.restrict _).map _) univ = (volume.restrict _) univ at h
    rw [Measure.map_apply hm MeasurableSet.univ,preimage_univ,
      Measure.restrict_apply_univ,Measure.restrict_apply_univ] at h
    exact congrArg ENNReal.toReal h.symm
  · rw [← layer_reducedSurface_add hn he hv a,
      integral_map hm.aemeasurable hw2.aestronglyMeasurable]
    simp only [layer_infDist_add]
  rw [← hvol,integral_map hm.aemeasurable hw.aestronglyMeasurable]
  simp only [layer_infDist_add]

end Crossing.Contact
end
