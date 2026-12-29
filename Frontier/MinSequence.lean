module

public import Frontier.SymmDiffLSC

@[expose] public section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K E : Set (Model.X n)} {g : Model.X n → ℝ} {a m : ℝ} {π : Measure (Model.X n × Model.X n)}

/-- Direct method for a single sublevel. Compactness is required only at
the energy of one comparison body. -/
theorem convex_min_of_sublevel {v C : ℝ} (hg : Measurable g)
    (h0 : ∃ B, Model.body B ∧ volume B = ENNReal.ofReal v ∧ Model.energy g B ≤ C)
    (hcompact : ∀ E : ℕ → Set (Model.X n), (∀ j, Model.body (E j)) →
      (∀ j, volume (E j) = ENNReal.ofReal v) → (∀ j, Model.energy g (E j) ≤ C) →
      ∃ (φ : ℕ → ℕ) (K : Set (Model.X n)), StrictMono φ ∧ Model.body K ∧
        volume K = ENNReal.ofReal v ∧
        Tendsto (fun j => volume (symmDiff (E (φ j)) K)) atTop (𝓝 0)) :
    ∃ K, Model.convexMin g v K ∧ Model.energy g K ≤ C := by
  let A : Set EReal := {r | ∃ B, Model.body B ∧ volume B = ENNReal.ofReal v ∧
    Model.energy g B ≤ C ∧ Model.energy g B = r}
  obtain ⟨B,hb,hv,hc⟩ := h0
  have hmem : Model.energy g B ∈ A := ⟨B,hb,hv,hc,rfl⟩
  obtain ⟨u,_,hu,hm⟩ := exists_seq_tendsto_sInf (show A.Nonempty from ⟨_,hmem⟩)
    (show BddBelow A from ⟨⊥,fun _ _ => bot_le⟩)
  change ∀ j, ∃ B, Model.body B ∧ volume B = ENNReal.ofReal v ∧
    Model.energy g B ≤ C ∧ Model.energy g B = u j at hm
  choose E hE hV hC heq using hm
  obtain ⟨φ,K,hφ,hK,hvol,ht⟩ := hcompact E hE hV hC
  have hl := energy_le_liminf_of_symmDiff (E := E ∘ φ) hK.1.measurableSet
    (fun j => (hE (φ j)).1.measurableSet) ht hK.1.measure_lt_top.ne hg
  have hu' : Tendsto (fun j => Model.energy g (E (φ j))) atTop (𝓝 (sInf A)) :=
    (hu.comp hφ.tendsto_atTop).congr' (Eventually.of_forall fun j => (heq (φ j)).symm)
  have hmin : Model.energy g K ≤ sInf A := hl.trans_eq hu'.liminf_eq
  have hKC := (hmin.trans (sInf_le hmem)).trans hc
  refine ⟨K,⟨hK,hvol,?_⟩,hKC⟩
  intro F hF hFV
  rcases le_total (Model.energy g F) (C : EReal) with hf|hf
  · exact hmin.trans (sInf_le (show Model.energy g F ∈ A from ⟨F,hF,hFV,hf,rfl⟩))
  · exact hKC.trans hf

end Crossing.Contact
end
