module

public import Frontier.PerturbedCorrelation

@[expose] public section

/-! Strict slack lets a deterministic plan retain any fixed amount of
the available comparison smaller than the optimal gap. -/
open Set Filter MeasureTheory
open scoped ContDiff
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K E : Set (Model.X n)} {g : Model.X n → ℝ} {b : ℝ}

theorem graph_below_gap (hg : ContDiff ℝ 2 g) (hcv : ConvexOn ℝ univ g)
    (hk : IsCompact K) (he : MeasurableSet E) (hm : volume E = volume K)
    (hi : IntegrableOn id E) (hb : b < Model.gap g K E) :
    ∃ π, Model.coupling K E π ∧ Integrable (Model.linearCost g) π ∧
      b < (Model.perimeter E).toReal - (Model.perimeter K).toReal +
        (∫ z, Model.linearCost g z ∂π) ∧
      ∃ T S : Model.X n → Model.X n, Measurable T ∧ Measurable S ∧
        ∀ᵐ z ∂π, T z.1 = z.2 ∧ S z.2 = z.1 := by
  obtain ⟨B,hB,hbound⟩ := correlation_error_bound hcv hk he hi
  let c := (Model.gap g K E - b)/(4*B)
  have hc : 0 < c := div_pos (sub_pos.mpr hb) (by positivity)
  have hbudget : c * (4*B) = Model.gap g K E - b := div_mul_cancel₀ _ (by positivity)
  obtain ⟨π,hπ,hgraph,hopt⟩ := perturbed_maximizer hg hcv hk he hm hi hc
  obtain ⟨ρ,hρ,_,hr⟩ := gap_attained_first_moment hcv hk he hm hi
  obtain ⟨hI,hL⟩ := coupling_linear_identity hcv hk he hi hπ
  refine ⟨π,hπ,hI,?_,hgraph⟩
  have hD := (abs_le.mp (hbound ρ hρ c hc)).1
  have hU := (abs_le.mp (hbound π hπ c hc)).2
  rw [(coupling_linear_identity hcv hk he hi hρ).2] at hr
  rw [hL]
  linarith only [hD,hU,hopt ρ hρ,hbudget,hr,hb]

end Crossing.Contact
end
