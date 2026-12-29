module

public import Frontier.ZeroGraph
public import Frontier.PositiveGraph
public import Frontier.StationaryShape

@[expose] public section

/-! At strict slack, approximate the optimal plan; at zero slack, use
the exact translation. The same positive lower bound works throughout. -/
open Set Filter MeasureTheory
open scoped ContDiff
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K E : Set (Model.X n)} {g : Model.X n → ℝ} {a : ℝ}

theorem stationary_square_graph (hn : 2 ≤ n)
    (hg : ContDiff ℝ 2 g) (hc : ConvexOn ℝ univ g) (h : StationaryGeometry g K a) :
    ∃ C : ℝ, 0 < C ∧ ∀ E, Model.finitePerimeter E → volume E = volume K →
      IntegrableOn id E → ∃ π, Model.coupling K E π ∧ Integrable (Model.linearCost g) π ∧
      C * (Model.asymmetry K E)^2 ≤ (Model.perimeter E).toReal - (Model.perimeter K).toReal +
        (∫ z, Model.linearCost g z ∂π) ∧
      ∃ T S : Model.X n → Model.X n, Measurable T ∧ Measurable S ∧
        ∀ᵐ z ∂π, T z.1 = z.2 ∧ S z.2 = z.1 := by
  obtain ⟨C,hC,hgap⟩ := stationary_square_gap hn hg hc h
  refine ⟨C/2,half_pos hC,?_⟩
  intro E hf hm hi
  have hle := hgap E hf hm hi
  have hz : 0 ≤ Model.gap g K E := (mul_nonneg hC.le (sq_nonneg _)).trans hle
  rcases hz.eq_or_lt with h0|hp
  · have ht := stationary_zero_translate hn hg hc h hf hm hi h0.symm
    obtain ⟨π,hπ,hI,heq,hTS⟩ := stationary_translate_graph (by omega) hg hc h ht
    exact ⟨π,hπ,hI,by linarith only [heq,hle,h0],hTS⟩
  · have hstrict : C/2 * (Model.asymmetry K E)^2 < Model.gap g K E := by
      linarith only [hle,hp]
    obtain ⟨π,hπ,hI,hlt,hTS⟩ := graph_below_gap hg hc h.1.1 hf.1 hm hi hstrict
    exact ⟨π,hπ,hI,hlt.le,hTS⟩

end Crossing.Contact
end
