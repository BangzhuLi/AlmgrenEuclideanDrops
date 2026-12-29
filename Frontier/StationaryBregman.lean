module

public import Frontier.BregmanIntegral
public import Frontier.EuclideanComparison

@[expose] public section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K E : Set (Model.X n)} {g : Model.X n → ℝ} {a m : ℝ} {π : Measure (Model.X n × Model.X n)}

/-- Passage to the shifted extended-real energy defined for the full model.
The input is a single plan at this competitor. -/
theorem energy_of_linear_comparison (hg : ConvexOn ℝ univ g)
    (hb : BddBelow (range g)) (hf : Model.finitePerimeter K) (he : Model.finitePerimeter E)
    (hv : volume K ≠ ⊤) (hw : volume E ≠ ⊤)
    (hi : IntegrableOn g K) (hj : IntegrableOn g E) (hπ : Model.coupling K E π)
    (hl : Integrable (Model.linearCost g) π)
    (hcmp : 0 ≤ (Model.perimeter E).toReal - (Model.perimeter K).toReal +
      ∫ z, Model.linearCost g z ∂π) :
    Integrable (bregmanCost g) π ∧
    Model.energy g K + ((∫ z, bregmanCost g z ∂π : ℝ) : EReal) ≤ Model.energy g E ∧
    Model.energy g K + (Model.bregman g K E : EReal) ≤ Model.energy g E ∧
    (StrictConvexOn ℝ univ g → Model.energy g E ≤ Model.energy g K → E =ᵐ[volume] K) := by
  obtain ⟨hI,hA,hS⟩ := real_energy_of_linear_comparison hg hf he hπ hi hj hl hcmp
  have hB : Model.energy g K + ((∫ z, bregmanCost g z ∂π : ℝ) : EReal) ≤
      Model.energy g E := by
    rw [energy_eq_real hf hv hb hi, energy_eq_real he hw hb hj, ← EReal.coe_add]
    exact EReal.coe_le_coe hA
  refine ⟨hI, hB, (add_le_add le_rfl (bregman_le_plan hg hπ hI)).trans hB, ?_⟩
  rw [energy_eq_real he hw hb hj, energy_eq_real hf hv hb hi, EReal.coe_le_coe_iff]
  exact hS

/-- Bounded competitors for a smooth stationary body. The same body serves
every competitor. Costs and marginals have unnormalized mass. -/
theorem stationary_bregman_plan (hn : 1 ≤ n)
    (hg : ContDiff ℝ 2 g) (hc : ConvexOn ℝ univ g) (hb : BddBelow (range g))
    (h : StationaryGeometry g K a) (hbE : Bornology.IsBounded E)
    (he : Model.finitePerimeter E) (hm : volume E = volume K) :
    ∃ π, Model.coupling K E π ∧ Integrable (bregmanCost g) π ∧
      Model.energy g K + ((∫ z, bregmanCost g z ∂π : ℝ) : EReal) ≤ Model.energy g E ∧
      Model.energy g K + (Model.bregman g K E : EReal) ≤ Model.energy g E ∧
      (StrictConvexOn ℝ univ g → Model.energy g E ≤ Model.energy g K → E =ᵐ[volume] K) := by
  obtain ⟨π,hπ,hl,hcmp⟩ := comparison_from_stationary_geometry hn hg
    (hc.subset (subset_univ K) h.1.2.1) h hbE he hm
  have hk := h.1.1
  have hi : IntegrableOn g K := hg.continuous.continuousOn.integrableOn_compact hk
  have hj : IntegrableOn g E :=
    (hg.continuous.continuousOn.integrableOn_compact hbE.isCompact_closure).mono_set subset_closure
  exact ⟨π,hπ, energy_of_linear_comparison hc hb (geometric_finite_perimeter h)
    he hk.measure_lt_top.ne hbE.measure_lt_top.ne hi hj hπ hl hcmp⟩

theorem stationary_bregman (hn : 1 ≤ n) (hg : ContDiff ℝ 2 g) (hc : ConvexOn ℝ univ g)
    (hb : BddBelow (range g)) (h : StationaryGeometry g K a)
    (hbE : Bornology.IsBounded E) (he : Model.finitePerimeter E) (hm : volume E = volume K) :
    Model.energy g K + (Model.bregman g K E : EReal) ≤ Model.energy g E := by
  obtain ⟨_,_,_,_,hB,_⟩ := stationary_bregman_plan hn hg hc hb h hbE he hm
  exact hB

theorem stationary_unique_bounded (hn : 1 ≤ n)
    (hg : ContDiff ℝ 2 g) (hs : StrictConvexOn ℝ univ g) (hb : BddBelow (range g))
    (h : StationaryGeometry g K a) (hbE : Bornology.IsBounded E)
    (he : Model.finitePerimeter E) (hm : volume E = volume K)
    (heq : Model.energy g E ≤ Model.energy g K) : E =ᵐ[volume] K := by
  obtain ⟨_,_,_,_,_,hS⟩ := stationary_bregman_plan hn hg hs.convexOn hb h hbE he hm
  exact hS hs heq

end Crossing.Contact
end
