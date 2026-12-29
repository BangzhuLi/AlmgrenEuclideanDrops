module

public import Frontier.UniformGraph
public import Frontier.SupportGap
public import Frontier.LocalComparison

@[expose] public section

/-! R22 Theorem 2. Neither the atlas, a surface measure, finite perimeter
of K nor a transport plan is an input to the geometric statement. -/

open Set Filter MeasureTheory
open scoped Topology ContDiff
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K E : Set (Model.X n)} {g : Model.X n → ℝ} {a : ℝ}

/-- Strong form. The dimension may be one, and g may be any
globally C² function convex on the reference body. -/
theorem comparison_from_stationary_geometry (hn : 1 ≤ n)
    (hg : ContDiff ℝ 2 g) (hc : ConvexOn ℝ K g) (h : StationaryGeometry g K a)
    (he : Bornology.IsBounded E) (hf : Model.finitePerimeter E) (hm : volume E = volume K) :
    ∃ π, Model.coupling K E π ∧ Integrable (Model.linearCost g) π ∧
      0 ≤ (Model.perimeter E).toReal - (Model.perimeter K).toReal +
        ∫ z, Model.linearCost g z ∂π :=
  comparison_of_uniform_bounds hn hg hc h (geometric_support_gap_of_stationary h)
    (fun _ _ ho => geometric_tangent_graphs h ho) he hf hm

/-- R22 Theorem 2 with explicit local defining functions and marginals.
The curvature is the trace of the shape operator with the outer sign. -/
theorem comparison_from_one_stationary_body (hn : 2 ≤ n)
    (hg : ContDiff ℝ ∞ g) (hc : ConvexOn ℝ univ g)
    (hk : IsCompact K) (hcv : Convex ℝ K) (hi : (interior K).Nonempty)
    (hs : ∀ p ∈ frontier K, ∃ U : Set (Model.X n), ∃ φ : Model.X n → ℝ,
      IsOpen U ∧ p ∈ U ∧ ContDiffOn ℝ ∞ φ U ∧ φ p = 0 ∧
      (∀ y ∈ U, (y ∈ K ↔ φ y ≤ 0) ∧ gradient φ y ≠ 0) ∧
      (∀ w : Model.X n, w ≠ 0 → inner ℝ (Model.normal φ p) w = 0 →
        0 < inner ℝ (fderiv ℝ (Model.normal φ) p w) w) ∧
      Model.divField (Model.normal φ) p + g p = a)
    (he : Bornology.IsBounded E) (hE : MeasurableSet E) (hp : Model.perimeter E < ⊤)
    (hm : volume E = volume K) :
    ∃ π : Measure (Model.X n × Model.X n), IsFiniteMeasure π ∧
      π.map Prod.fst = volume.restrict K ∧ π.map Prod.snd = volume.restrict E ∧
      Integrable (fun z => inner ℝ (gradient g z.1) (z.2 - z.1)) π ∧
      0 ≤ (Model.perimeter E).toReal - (Model.perimeter K).toReal +
        ∫ z, inner ℝ (gradient g z.1) (z.2 - z.1) ∂π := by
  obtain ⟨π,⟨hf,hx,hy⟩,hi',hπ⟩ := comparison_from_stationary_geometry
    (a := a) (by omega) (hg.of_le (by norm_num)) (hc.subset (subset_univ K) hcv)
    ⟨⟨hk,hcv,hi⟩,hs⟩ he ⟨hE,hp⟩ hm
  exact ⟨π,hf,hx,hy,hi',hπ⟩

/-- Legacy comparison interface, with no external proof obligations. -/
theorem euclidean_comparison (n : ℕ) : Model.comparison n :=
  comparison_of_local_geometry (fun _ _ _ h => geometric_support_gap_of_stationary h)
    (fun _ _ _ h _ _ ho => geometric_tangent_graphs h ho)

end Crossing.Contact
end
