import Frontier.BVLocalLimit
import Mathlib.MeasureTheory.Measure.Real

/-! Recover local L¹ convergence for the original Cauchy sequence, not
just the a.e. convergent subsequence. -/
open Set Filter Metric MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {E : ℕ → Set (Model.X n)} {F D : Set (Model.X n)}
  {φ : ℕ → ℕ}

/-- Once a cofinal subsequence stabilizes a.e., all indices converge
in L¹ on each bounded window. -/
theorem bv_local_cauchy_tendsto
    (hc : ∀ R ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ j k : ℕ, N ≤ j → N ≤ k →
      volume.real (closedBall (0 : Model.X n) R ∩ (E j \ E k)) ≤ ε)
    (hm : ∀ j, MeasurableSet (E j)) (hf : MeasurableSet F)
    (hφ : Tendsto φ atTop atTop)
    (hae : ∀ᵐ x ∂volume, ∀ᶠ j in atTop, x ∈ E (φ j) ↔ x ∈ F)
    (hd : Bornology.IsBounded D) :
    Tendsto (fun j => ∫ x in D,
      ‖(E j).indicator (fun _ => (1:ℝ)) x - F.indicator (fun _ => (1:ℝ)) x‖)
        atTop (𝓝 0) := by
  obtain ⟨R,hR⟩ := hd.subset_closedBall 0
  let B := closedBall (0 : Model.X n) R
  have hfB : volume B ≠ ⊤ := (isCompact_closedBall _ _).measure_ne_top
  simp_rw [bv_indicator_diff_mass hf (hm _)]
  refine tendsto_order.mpr ⟨fun _ hr => Eventually.of_forall
    (fun _ => hr.trans_le measureReal_nonneg),?_⟩
  intro ε hε
  obtain ⟨N,hN⟩ := hc R (ε/3) (by positivity)
  filter_upwards [eventually_ge_atTop N] with j hj
  have hh : ∀ᵐ x ∂volume, ∀ᶠ k in atTop,
      x ∈ symmDiff (E j) (E (φ k)) ↔ x ∈ symmDiff (E j) F := by
    filter_upwards [hae] with x hx
    filter_upwards [hx] with k hk
    simp only [mem_symmDiff,hk]
  have hl := bv_local_mass_tendsto (D := D)
    (fun k => (hm j).symmDiff (hm (φ k))) ((hm j).symmDiff hf) hh hd.measure_lt_top.ne
  refine lt_of_le_of_lt (le_of_tendsto hl ?_) (show ε/3 + ε/3 < ε by linarith)
  filter_upwards [hφ.eventually (eventually_ge_atTop N)] with k hk
  let A := B ∩ (E j \ E (φ k))
  let A' := B ∩ (E (φ k) \ E j)
  have hsub : symmDiff (E j) (E (φ k)) ∩ D ⊆ A ∪ A' := by
    rintro x ⟨hx,hxD⟩
    exact (mem_symmDiff.mp hx).imp (fun h => ⟨hR hxD,h⟩) (fun h => ⟨hR hxD,h⟩)
  have hd' : volume (A ∪ A') ≠ ⊤ :=
    measure_ne_top_of_subset (union_subset inter_subset_left inter_subset_left) hfB
  exact (measureReal_mono hsub hd').trans ((measureReal_union_le A A').trans
    (add_le_add (hN _ _ hj hk) (hN _ _ hk hj)))

end Crossing.Contact
end
