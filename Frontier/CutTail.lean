module

public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Frontier.BallSelection
public import Frontier.PerimeterLSC

@[expose] public section

/-! Tail bounds and a common center for volume repair. -/
open Set Filter MeasureTheory Metric
open MeasureTheory.Measure
open scoped Topology ContDiff NNReal ENNReal Pointwise
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K : Set (Model.X n)} {p u x : Model.X n} {r t b : ℝ}
variable {g : Model.X n → ℝ} {v a : ℝ}

variable {E A C D : Set (Model.X n)} {q : Model.X n} {ε R ρ : ℝ}

/-- One point where every small ball has positive unused volume. -/
theorem exists_fill_center (hn : 1 ≤ n) (he : MeasurableSet E) (hv : volume E ≠ ⊤) :
    ∃ q : Model.X n, ∀ ρ : ℝ, 0 < ρ → 0 < volume (Eᶜ ∩ closedBall q ρ) := by
  have hd : 1 ≤ Module.finrank ℝ (Model.X n) := by
    simpa only [Model.X,finrank_euclideanSpace_fin] using hn
  let _ : Nontrivial (Model.X n) := Module.nontrivial_of_finrank_pos (R := ℝ) hd
  have hμ : volume.restrict Eᶜ ≠ 0 := by
    rw [Ne,Measure.restrict_eq_zero]
    intro h
    have h' := measure_add_measure_compl (μ := volume) he
    rw [h,add_zero,measure_univ_of_isAddLeftInvariant] at h'
    exact hv h'
  obtain ⟨q,hq⟩ := Measure.nonempty_support hμ
  refine ⟨q,fun ρ hρ => ?_⟩
  have h := (Measure.mem_support_iff_forall _).mp hq _ (closedBall_mem_nhds q hρ)
  rwa [Measure.restrict_apply measurableSet_closedBall, inter_comm] at h

theorem outside_volume_tendsto (he : MeasurableSet E) (hv : volume E ≠ ⊤) (q : Model.X n) :
    Tendsto (fun R : ℝ => volume (E \ closedBall q R)) atTop (𝓝 0) := by
  let S := fun R : ℝ => E \ closedBall q R
  have hs : Antitone S := fun _ _ h _ hx => ⟨hx.1,fun hc => hx.2 (closedBall_subset_closedBall h hc)⟩
  have hz : (⋂ R, S R) = ∅ := by
    refine eq_empty_of_forall_notMem fun x hx => ?_
    exact (mem_iInter.mp hx (dist x q)).2 (mem_closedBall.mpr le_rfl)
  have ht := tendsto_measure_iInter_atTop (μ := volume) (s := S)
    (fun _ => (he.diff measurableSet_closedBall).nullMeasurableSet) hs
    ⟨0,ne_top_of_le_ne_top hv (measure_mono sdiff_subset)⟩
  rwa [hz,measure_empty] at ht

theorem outside_cost_tendsto (he : MeasurableSet E) (hv : volume E ≠ ⊤)
    {f : Model.X n → ℝ≥0∞} (hi : (∫⁻ y in E, f y) ≠ ⊤) (q : Model.X n) :
    Tendsto (fun R : ℝ => ∫⁻ y in E \ closedBall q R, f y) atTop (𝓝 0) := by
  let S := fun R : ℝ => E \ closedBall q R
  have hlim : Tendsto ((volume.restrict E) ∘ S) atTop (𝓝 0) := by
    refine (outside_volume_tendsto he hv q).congr' (Eventually.of_forall fun R => ?_)
    rw [Function.comp_apply,Measure.restrict_apply' he]
    exact congrArg volume (inter_eq_self_of_subset_left sdiff_subset).symm
  have ht := tendsto_setLIntegral_zero hi hlim
  simpa only [S,Measure.restrict_restrict_of_subset sdiff_subset] using ht

end Crossing.Contact
end
