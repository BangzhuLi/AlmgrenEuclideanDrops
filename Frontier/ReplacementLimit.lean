module

public import Frontier.Replacement
public import Frontier.CutTail

@[expose] public section

/-! Repaired competitors converge against every fixed integrable test. -/
open Set Filter MeasureTheory Metric
open MeasureTheory.Measure
open scoped Topology ContDiff NNReal ENNReal Pointwise
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K : Set (Model.X n)} {p u x : Model.X n} {r t b : ℝ}
variable {g : Model.X n → ℝ} {v a : ℝ}

variable {E A D : Set (Model.X n)} {y : Model.X n} {ε d B τ : ℝ}


theorem replacement_integral_tendsto {R η : ℕ → ℝ} {P : ℕ → Set (Model.X n)}
    (he : MeasurableSet E) (hv : volume E ≠ ⊤) (hR : Tendsto R atTop atTop)
    (h : ∀ j, Replacement g E (E ∩ closedBall 0 (R j)) (E \ closedBall 0 (R j)) (P j) (η j))
    {f : Model.X n → ℝ} (hf : Integrable f) :
    Tendsto (fun j => ∫ z in (E ∩ closedBall 0 (R j)) ∪ P j, f z)
      atTop (𝓝 (∫ z in E, f z)) := by
  let C := fun j => E \ closedBall (0 : Model.X n) (R j)
  have ht : Tendsto (volume ∘ C) atTop (𝓝 0) := (outside_volume_tendsto he hv 0).comp hR
  have hp : Tendsto (volume ∘ P) atTop (𝓝 0) :=
    ht.congr' (Eventually.of_forall fun j => (h j).mass)
  have ha := ((tendsto_const_nhds (x := ∫ z in E, f z)).sub
    (hf.tendsto_setIntegral_nhds_zero ht)).add (hf.tendsto_setIntegral_nhds_zero hp)
  rw [sub_zero,add_zero] at ha
  refine ha.congr' (Eventually.of_forall fun j => ?_)
  dsimp only [C]
  rw [setIntegral_union ((h j).free.mono_left inter_subset_left) (h j).patch
    hf.integrableOn hf.integrableOn]
  have hsplit := setIntegral_union (f := f) (h j).sep (h j).tail hf.integrableOn hf.integrableOn
  rw [(h j).split] at hsplit
  rw [hsplit,add_sub_cancel_right]

theorem replacement_symmDiff {C : Set (Model.X n)}
    (h : Replacement g E A C D ε) :
    volume (symmDiff (A ∪ D) E) = volume C + volume C := by
  have ha : A ⊆ E := h.split ▸ (subset_union_left : A ⊆ A ∪ C)
  have hc : C ⊆ E := h.split ▸ (subset_union_right : C ⊆ A ∪ C)
  have hs : symmDiff (A ∪ D) E = C ∪ D := by
    have hf := Set.disjoint_left.mp h.free
    have hp := Set.disjoint_left.mp h.sep
    ext z
    rw [Set.mem_symmDiff]
    have he : z ∈ E → z ∈ A ∨ z ∈ C := fun hz => (h.split.symm ▸ hz : z ∈ A ∪ C)
    simp only [mem_union]
    have h1 := @hf z
    have h2 := @hp z
    have h3 := @ha z
    have h4 := @hc z
    tauto
  rw [hs,measure_union (h.free.mono_left hc) h.patch,← h.mass]


end Crossing.Contact
end
