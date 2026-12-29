module

public import Frontier.StationaryCompletion
public import Frontier.PlaneRate

@[expose] public section

/-! Paper I §1.4, stationary quadratic gap. The potential on the target
may grow arbitrarily or fail to be coercive. Only the first moment enters. -/
open Set MeasureTheory MeasureTheory.Measure
open scoped ENNReal ContDiff
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K E : Set (Model.X n)} {g : Model.X n → ℝ} {a : ℝ}

theorem stationary_square_gap (hn : 2 ≤ n)
    (hg : ContDiff ℝ 2 g) (hc : ConvexOn ℝ univ g) (h : StationaryGeometry g K a) :
    ∃ C : ℝ, 0 < C ∧ ∀ E, Model.finitePerimeter E → volume E = volume K →
      IntegrableOn id E → C * (Model.asymmetry K E)^2 ≤ Model.gap g K E := by
  obtain ⟨f,hf,_,hfg⟩ := coercive_completion_on_compact hc h.1.1
  have hm := stationary_convex_min_completion hn hg hc h hf hfg
  have hv : 0 < (volume K).toReal :=
    ENNReal.toReal_pos (measure_pos_of_nonempty_interior volume h.1.2.2).ne'
      h.1.1.measure_ne_top
  obtain ⟨c,hc',hq⟩ := geometric_support_gap_of_stationary h
  obtain ⟨C,hC,hE⟩ := square_rate_of_quadratic_support hn hv hf hm hc' hq
  have hgap := (measurable_energy_iff_first_moment_gap hn hv hf h.1 hm.2.1).mp hE
  refine ⟨C,hC,?_⟩
  intro E hp hvol hi
  rw [← gap_congr_source h.1.1.measurableSet hp.1 hfg]
  exact hgap E ⟨hv,hp,hvol.trans hm.2.1⟩ hi

/-- The quadratic gap is realized by a genuine coupling. This lemma
does not yet assert invertibility or determinism of the coupling. -/
theorem stationary_square_plan (hn : 2 ≤ n)
    (hg : ContDiff ℝ 2 g) (hc : ConvexOn ℝ univ g) (h : StationaryGeometry g K a) :
    ∃ C : ℝ, 0 < C ∧ ∀ E, Model.finitePerimeter E → volume E = volume K →
      IntegrableOn id E → ∃ π, Model.coupling K E π ∧ Integrable (Model.linearCost g) π ∧
        C * (Model.asymmetry K E)^2 ≤ Model.gap g K E ∧
        Model.gap g K E = (Model.perimeter E).toReal - (Model.perimeter K).toReal +
          ∫ z, Model.linearCost g z ∂π := by
  obtain ⟨C,hC,hgap⟩ := stationary_square_gap hn hg hc h
  refine ⟨C,hC,?_⟩
  intro E hp hvol hi
  obtain ⟨π,hπ,hI,_,he⟩ :=
    comparison_from_stationary_geometry_first_moment hn hg hc h hp hvol hi
  exact ⟨π,hπ,hI,hgap E hp hvol hi,he⟩

end Crossing.Contact
end
