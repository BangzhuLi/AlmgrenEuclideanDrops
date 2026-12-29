module

public import Frontier.Replacement
public import Frontier.Splice

@[expose] public section

/-! Stability of the Bregman infimum under a change of the second marginal. -/
open Set Filter MeasureTheory Metric
open MeasureTheory.Measure
open scoped Topology ContDiff NNReal ENNReal Pointwise
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K : Set (Model.X n)} {p u x : Model.X n} {r t b : ℝ}
variable {g : Model.X n → ℝ} {v a : ℝ}

variable {E A C D : Set (Model.X n)} {q : Model.X n} {ε R ρ : ℝ}

/-- Compare the two infima by splicing each plan separately.
No minimizing plan and no continuity of the gradient are needed. -/
theorem Replacement.bregman_le (h : Replacement g E A C D ε) (hk : MeasurableSet K)
    {F : Model.X n → ℝ≥0∞} (hf : Measurable F)
    (hb : ∀ x ∈ K, ∀ y, ENNReal.ofReal (g y - g x - Model.linearCost g (x,y)) ≤ F y) :
    Model.bregman g K E ≤ Model.bregman g K (A ∪ D) + ∫⁻ y in C, F y := by
  have ha : A ⊆ E := h.split ▸ (subset_union_left : A ⊆ A ∪ C)
  apply tsub_le_iff_right.mp
  refine le_iInf fun π => le_iInf fun hπ => tsub_le_iff_right.mpr ?_
  obtain ⟨ν,hν,hcost⟩ := splice_coupling hk h.keep h.tail h.sep
    (h.free.mono_left ha) h.mass hπ
  rw [h.split] at hν
  let c : Model.X n × Model.X n → ℝ≥0∞ := fun z =>
    ENNReal.ofReal (g z.2 - g z.1 - Model.linearCost g z)
  have hlow : Model.bregman g K E ≤ ∫⁻ z, c z ∂ν := iInf₂_le ν hν
  exact hlow.trans (hcost c F hf (fun x hx y _ => hb x hx y))

theorem Replacement.energy_le (h : Replacement g E A C D ε) (hg : Model.potential g)
    (he : Model.finitePerimeter E) (hv : volume E ≠ ⊤) (hi : IntegrableOn g E) :
    Model.energy g (A ∪ D) ≤ Model.energy g E + (ε : EReal) := by
  rw [energy_eq_real_bounded h.finite h.bound hg,
    energy_eq_real he hv (potential_bddBelow hg) hi,← EReal.coe_add]
  exact EReal.coe_le_coe (by linarith only [h.perimeter,h.potential_le hg hv hi])

end Crossing.Contact
end
