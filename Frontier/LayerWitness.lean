import Frontier.LayerSourceShift
/-! Keep the numerical constant and push forward the particular witnessing plan. -/
open Set Filter Metric MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace Crossing.Contact
open Alignment
variable {n : ℕ} {K E : Set (Model.X n)}
  {g : Model.X n → ℝ} {v C : ℝ} {π : Measure (Model.X n × Model.X n)} {t : Model.X n}

def LayerWitness (g : Model.X n → ℝ) (K E : Set (Model.X n)) (C : ℝ)
    (π : Measure (Model.X n × Model.X n)) (t : Model.X n) : Prop :=
  Model.coupling K E π ∧ (∀ z, planCost π t ≤ planCost π z) ∧
  let F := (fun y => y-t) '' E
  planCost π t + volume.real (symmDiff F K)^2 +
    (∫ y, (min 1 (infDist y (frontier K)))^2 ∂reducedSurface F) +
    (∫ y in symmDiff F K, min 1 (infDist y (frontier K))) ≤ C * Model.gap g K E

def UniformLayer (g : Model.X n → ℝ) (K : Set (Model.X n)) (v C : ℝ) : Prop :=
  ∀ E : Set (Model.X n), Model.finitePerimeter E → volume E = ENNReal.ofReal v →
    IntegrableOn id E → ∃ π t, LayerWitness g K E C π t

theorem hasLayerLaw_uniform_iff :
    HasLayerLaw g K v reducedSurface ↔ ∃ C, 0 < C ∧ UniformLayer g K v C := Iff.rfl

theorem LayerWitness.add (h : LayerWitness g K E C π t) (hn : 1 ≤ n)
    (hk : MeasurableSet K) (he : Model.finitePerimeter E) (hv : volume E ≠ ⊤)
    (a : Model.X n) (hgap : Model.gap g ((fun x => x+a) '' K) E = Model.gap g K E) :
    LayerWitness g ((fun x => x+a) '' K) E C (π.map (layerSourceShift a)) (t-a) := by
  obtain ⟨hp,ht,hb⟩ := h
  refine ⟨layerSourceShift_coupling hk hp a,layerSourceShift_min ht a,?_⟩
  obtain ⟨hf,hv'⟩ := recenter_finite_for_layer hn he hv t
  obtain ⟨hm,hs,hw⟩ := layer_set_add hn hk hf hv' a
  dsimp only
  rw [layerSourceShift_cost,layer_recenter_add,hm,hs,hw,hgap]
  exact hb

theorem UniformLayer.add (h : UniformLayer g K v C) (hn : 1 ≤ n)
    (hk : MeasurableSet K) (a : Model.X n)
    (hgap : ∀ E, Model.gap g ((fun x => x+a) '' K) E = Model.gap g K E) :
    UniformLayer g ((fun x => x+a) '' K) v C := by
  intro E he hv hi
  obtain ⟨π,t,H⟩ := h E he hv hi
  exact ⟨_,_,H.add hn hk he (hv.trans_ne ENNReal.ofReal_ne_top) a (hgap E)⟩

end Crossing.Contact
end
