import Frontier.GlueCharts

/-! Glue positive measures without assuming finite mass at the domain boundary. -/
open Set MeasureTheory Filter Metric
open scoped NNReal ENNReal Topology
noncomputable section
namespace Crossing.Contact
open Crossing.Alex OAI.WeakMTWTransport
variable {n : ℕ} {ψ φ f : Model.X n → ℝ} {S V E : Set (Model.X n)}
    {L : ℝ≥0} {μ : Measure (Model.X n)} {v w : Model.X n}

theorem positive_glue_open (ho : IsOpen S)
    (P : Set (Model.X n) → Measure (Model.X n) → Prop)
    (ex : ∀ V, IsOpen V → IsCompact (closure V) → closure V ⊆ S →
      ∃ μ : Measure (Model.X n), μ.Regular ∧ P V μ)
    (unique : ∀ V U, IsOpen V → IsOpen U → ∀ μ ν : Measure (Model.X n),
      μ.Regular → ν.Regular → P V μ → P U ν →
        μ.restrict (V ∩ U) = ν.restrict (V ∩ U)) :
    ∃ m : Measure (Model.X n), SigmaFinite m ∧ m Sᶜ = 0 ∧
      ∀ V, IsOpen V → V ⊆ S → ∀ μ : Measure (Model.X n), μ.Regular →
        P V μ → m.restrict V = μ.restrict V := by
  obtain ⟨W,hW,hw⟩ := open_chart_cover ho
  choose ρ hρ hp using fun i => ex (W i) (hw i).1 (hw i).2.1 (hw i).2.2
  let m := Measure.sum (fun i => (ρ i).restrict (disjointed W i))
  have he : ∀ V, IsOpen V → V ⊆ S → ∀ μ : Measure (Model.X n), μ.Regular →
      P V μ → m.restrict V = μ.restrict V := by
    intro V hv hV μ hμ h
    exact glue_open_tests (fun i => (hw i).1) ρ hv (by rwa [hW])
      (fun i => unique (W i) V (hw i).1 hv _ _ (hρ i) hμ (hp i) h)
  have hz : m Sᶜ = 0 := by
    unfold m
    rw [Measure.sum_apply _ ho.measurableSet.compl]
    apply ENNReal.tsum_eq_zero.mpr
    intro i
    have hs := (disjointed_le W i).trans (subset_closure.trans (hw i).2.2)
    rw [Measure.restrict_apply ho.measurableSet.compl, disjoint_iff_inter_eq_empty.mp
      (disjoint_compl_left.mono_right hs),measure_empty]
  refine ⟨m,?_,hz,he⟩
  refine Measure.sigmaFinite_of_countable ((countable_range W).insert Sᶜ) ?_ ?_
  · rintro t (rfl | ⟨i,rfl⟩)
    · exact hz.trans_lt ENNReal.zero_lt_top
    let : (ρ i).Regular := hρ i
    have h := he (W i) (hw i).1 (subset_closure.trans (hw i).2.2) _ (hρ i) (hp i)
    have hf : m (W i) = ρ i (W i) := by
      simpa only [Measure.restrict_apply_univ] using congrArg
        (fun a : Measure (Model.X n) => a univ) h
    exact hf.trans_lt ((measure_mono subset_closure).trans_lt (hw i).2.1.measure_lt_top)
  · rw [sUnion_insert, sUnion_range, hW,compl_union_self]

end Crossing.Contact
end
