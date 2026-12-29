module

public import Frontier.EnergyBridge

@[expose] public section

/-! Disjoint replacement without dilation of the competitor. -/
open Set Filter MeasureTheory Metric
open MeasureTheory.Measure
open scoped Topology ContDiff NNReal ENNReal Pointwise
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K : Set (Model.X n)} {p u x : Model.X n} {r t b : ℝ}
variable {g : Model.X n → ℝ} {v a : ℝ}

variable {E A C D : Set (Model.X n)} {q : Model.X n} {ε R ρ : ℝ}

/-- A and C split the original competitor. A and D give the bounded one.
The last field orders the two pieces by their actual potential values. -/
structure Replacement (g : Model.X n → ℝ) (E A C D : Set (Model.X n)) (ε : ℝ) : Prop where
  split : A ∪ C = E
  keep : MeasurableSet A
  tail : MeasurableSet C
  patch : MeasurableSet D
  sep : Disjoint A C
  free : Disjoint E D
  mass : volume C = volume D
  bound : Bornology.IsBounded (A ∪ D)
  finite : Model.finitePerimeter (A ∪ D)
  perimeter : (Model.perimeter (A ∪ D)).toReal ≤ (Model.perimeter E).toReal + ε
  price : ∃ M : ℝ, (∀ x ∈ D, g x ≤ M) ∧ (∀ x ∈ C, M ≤ g x)

theorem Replacement.adm (h : Replacement g E A C D ε) (he : Model.adm v E) :
    Model.adm v (A ∪ D) := by
  have ha : A ⊆ E := h.split ▸ (subset_union_left : A ⊆ A ∪ C)
  refine ⟨he.1,h.finite,?_⟩
  rw [measure_union (h.free.mono_left ha) h.patch,← h.mass,← measure_union h.sep h.tail,
    h.split,he.2.2]

theorem Replacement.potential_le (h : Replacement g E A C D ε) (hg : Model.potential g)
    (hv : volume E ≠ ⊤) (hi : IntegrableOn g E) :
    (∫ x in A ∪ D, g x) ≤ ∫ x in E, g x := by
  have ha : A ⊆ E := h.split ▸ (subset_union_left : A ⊆ A ∪ C)
  have hc : C ⊆ E := h.split ▸ (subset_union_right : C ⊆ A ∪ C)
  have hf := ne_top_of_le_ne_top hv (measure_mono hc)
  have hiD : IntegrableOn g D :=
    ((hg.1.continuousOn isOpen_univ).mono (subset_univ _)
      |>.integrableOn_compact h.bound.isCompact_closure).mono_set
        (subset_union_right.trans subset_closure)
  obtain ⟨M,hD,hC⟩ := h.price
  have hMD : IntegrableOn (fun _ => M) D := integrableOn_const (h.mass ▸ hf)
  have hMC : IntegrableOn (fun _ => M) C := integrableOn_const hf
  have hcost : (∫ x in D, g x) ≤ ∫ x in C, g x := by
    refine (setIntegral_mono_on hiD hMD h.patch hD).trans ?_
    rw [setIntegral_const,Measure.real,← h.mass,← Measure.real,← setIntegral_const]
    exact setIntegral_mono_on hMC (hi.mono_set hc) h.tail hC
  rw [setIntegral_union (h.free.mono_left ha) h.patch (hi.mono_set ha) hiD,← h.split,
    setIntegral_union h.sep h.tail (hi.mono_set ha) (hi.mono_set hc)]
  exact add_le_add le_rfl hcost

end Crossing.Contact
end
