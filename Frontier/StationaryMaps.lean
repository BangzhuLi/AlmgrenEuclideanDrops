module

public import Frontier.GraphRealization
public import Frontier.StationaryGraphs

@[expose] public section

/-! Realize the comparison by an invertible transport on the original
Borel representatives. The positive constant is uniform over all targets. -/
open Set Filter MeasureTheory MeasureTheory.Measure
open scoped ContDiff
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K : Set (Model.X n)} {g : Model.X n → ℝ} {a : ℝ}

theorem stationary_square_map (hn : 2 ≤ n)
    (hg : ContDiff ℝ 2 g) (hc : ConvexOn ℝ univ g) (h : StationaryGeometry g K a) :
    ∃ C : ℝ, 0 < C ∧ ∀ E, Model.finitePerimeter E → volume E = volume K →
      IntegrableOn id E → ∃ T S : Model.X n → Model.X n, Measurable T ∧ Measurable S ∧
      MapsTo T K E ∧ MapsTo S E K ∧
      (volume.restrict K).map T = volume.restrict E ∧
      (volume.restrict E).map S = volume.restrict K ∧
      (∀ᵐ x ∂volume.restrict K, S (T x) = x) ∧
      (∀ᵐ y ∂volume.restrict E, T (S y) = y) ∧
      IntegrableOn (fun x => inner ℝ (gradient g x) (T x - x)) K ∧
      (let D := (Model.perimeter E).toReal - (Model.perimeter K).toReal +
         (∫ x in K, inner ℝ (gradient g x) (T x - x))
       C * (Model.asymmetry K E)^2 ≤ D ∧ D ≤ Model.gap g K E) := by
  obtain ⟨C,hC,hbound⟩ := stationary_square_graph hn hg hc h
  refine ⟨C,hC,?_⟩
  intro E hf hm hi
  obtain ⟨π,hπ,hI,hlo,hgr⟩ := hbound E hf hm hi
  have hK : 0 < volume K := measure_pos_of_nonempty_interior volume h.1.2.2
  have hE : 0 < volume E := hm.symm ▸ hK
  obtain ⟨T,S,hT,hS,ht,hs,h₁,h₂,h₃,h₄,hmap⟩ := maps_of_coupling_graphs
    h.1.1.measurableSet hf.1 (nonempty_of_measure_ne_zero hK.ne')
      (nonempty_of_measure_ne_zero hE.ne') hπ hgr
  have hhi := (gap_le_iff_forall_couplings hc h.1.1 hf.1 hm hi).mp le_rfl π hπ
  have hW : Measurable (fun x => (x,T x)) := measurable_id.prodMk hT
  rw [← hmap] at hI hlo hhi
  rw [integral_map hW.aemeasurable hI.aestronglyMeasurable] at hlo hhi
  exact ⟨T,S,hT,hS,ht,hs,h₁,h₂,h₃,h₄,
    (integrable_map_measure hI.aestronglyMeasurable hW.aemeasurable).mp hI,hlo,hhi⟩

end Crossing.Contact
end
