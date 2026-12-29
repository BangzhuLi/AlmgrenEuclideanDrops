module

public import Frontier.GeometricGauss

@[expose] public section

open Set Filter MeasureTheory
open scoped Topology ContDiff
noncomputable section
namespace Crossing.Contact

variable {n : ℕ} {K E : Set (Model.X n)} {g : Model.X n → ℝ} {a : ℝ}

/-- Single-body comparison using only uniform support and graph estimates
in addition to the local defining functions. The graph interface does not
need control of the normal extension away from the skin. -/
theorem comparison_of_uniform_bounds (hn : 1 ≤ n)
    (hg : ContDiff ℝ 2 g) (hc : ConvexOn ℝ K g) (h : StationaryGeometry g K a)
    (hgap : ∃ c : ℝ, 0 < c ∧ ∀ p v, Outer K p v → ∀ y ∈ K,
      c * ‖y-p‖^2 ≤ inner ℝ v (p-y))
    (hgraph : ∀ V : Model.X n → Model.X n, ContDiff ℝ 2 V → (∀ y v, Outer K y v → V y = v) →
      ∃ ρ B : ℝ, 0 < ρ ∧ ∀ y v, Outer K y v → TangentGraph K V y ρ B)
    (he : Bornology.IsBounded E) (hf : Model.finitePerimeter E) (hm : volume E = volume K) :
    ∃ π, Model.coupling K E π ∧ Integrable (Model.linearCost g) π ∧
      0 ≤ (Model.perimeter E).toReal - (Model.perimeter K).toReal +
        ∫ z, Model.linearCost g z ∂π := by
  obtain ⟨V,hv,ho⟩ := geometric_normal h
  obtain ⟨σ,_,_,hG,_,_⟩ := geometric_gauss h.1 (hv.of_le (by decide)) ho
  obtain ⟨c,hp,hu⟩ := hgap
  obtain ⟨ρ,B,hr,ht⟩ := hgraph V hv ho
  obtain ⟨M,hA⟩ := geometry_atlas h hv ho hp hr hu ht
  exact global_comparison_of_atlas hn h.1 hg hc hA hv ho hG he hf hm

/-- Remaining obligations in the original comparison. The bounds do not
involve competitors or integral inequalities, nor any perimeter assumption. -/
theorem comparison_of_local_geometry
    (gap : ∀ (f : Model.X n → ℝ) (S : Set (Model.X n)) (b : ℝ), StationaryGeometry f S b →
      ∃ c : ℝ, 0 < c ∧ ∀ p v, Outer S p v → ∀ y ∈ S,
        c * ‖y-p‖^2 ≤ inner ℝ v (p-y))
    (graph : ∀ (f : Model.X n → ℝ) (S : Set (Model.X n)) (b : ℝ), StationaryGeometry f S b →
      ∀ V : Model.X n → Model.X n, ContDiff ℝ 2 V → (∀ y v, Outer S y v → V y = v) →
        ∃ ρ B : ℝ, 0 < ρ ∧ ∀ y v, Outer S y v → TangentGraph S V y ρ B) :
    Model.comparison n := by
  intro hn f S b hf hc hS E he hfp hm
  have h := stationary_geometry hS
  exact comparison_of_uniform_bounds (by omega) (hf.of_le (by norm_num))
    (hc.subset (subset_univ _) h.1.2.1) h (gap f S b h) (graph f S b h) he hfp hm

end Crossing.Contact
end
