module

public import Frontier.VagueMarginal
public import Frontier.DisplacementConvolution

@[expose] public section

open Set Filter MeasureTheory MeasureTheory.Measure
open scoped Topology ENNReal
noncomputable section
namespace Crossing.Contact
variable {n : ℕ}

/-- Paper I §10.1 restricted-volume version for an arbitrary sequence
of sets with the correct source mass and local L¹ convergence. -/
theorem exists_source_displacement_vague_limit
    {K : Set (Model.X n)} {A : ℕ → Set (Model.X n)}
    {T : ℕ → Model.X n → Model.X n}
    (hk : volume K ≠ ∞) (ha : ∀ j, volume (A j) = volume K)
    (ht : ∀ j, AEMeasurable (T j) (volume.restrict (A j)))
    (hmeas : ∀ j, MeasurableSet (A j)) (hkmeas : MeasurableSet K)
    (hs : ∀ S : Set (Model.X n), IsCompact S →
      Tendsto (fun j => volume (symmDiff (A j) K ∩ S)) atTop (𝓝 0)) :
    ∃ (φ : ℕ → ℕ) (ρ : Measure (Model.X n × Model.X n)), StrictMono φ ∧
      IsFiniteMeasure ρ ∧ ρ univ ≤ volume K ∧ ρ.fst ≤ volume.restrict K ∧
      ∀ G : Model.X n × Model.X n → ℝ, Continuous G → HasCompactSupport G →
        Tendsto (fun j => ∫ x in A (φ j), G (x,T (φ j) x - x)) atTop
          (𝓝 (∫ z, G z ∂ρ)) := by
  have : IsFiniteMeasure (volume.restrict K) := ⟨by rw [restrict_apply_univ]; exact hk.lt_top⟩
  exact exists_displacement_vague_subseq_fst_le (fun j => volume.restrict (A j)) T hk
    (fun j => by rw [restrict_apply_univ,ha j]) ht
    (fun _ hc hgc => target_test_of_local_symmDiff hmeas hkmeas hs hc hgc)


end Crossing.Contact
end
