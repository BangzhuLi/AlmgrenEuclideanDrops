module

public import Frontier.BVRecenter
public import Frontier.BVLocalLimit
public import Frontier.PerimeterLSC

@[expose] public section

/-! Local compactness after translations, without assuming tightness.
The limiting set has positive mass. No claim of full mass is made here. -/
open Set Filter Metric MeasureTheory MeasureTheory.Measure
open scoped Topology ENNReal
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {A : ℕ → Set (Model.X n)} {m P : ℝ}

theorem local_sdiff_of_eventual {F : Set (Model.X n)} (hm : ∀ j, MeasurableSet (A j))
    (hf : MeasurableSet F)
    (hae : ∀ᵐ x ∂volume, ∀ᶠ j in atTop, x ∈ A j ↔ x ∈ F)
    (D : Set (Model.X n)) (hd : volume D ≠ ⊤) :
    Tendsto (fun j => volume (symmDiff (A j) F ∩ D)) atTop (𝓝 0) := by
  have ha : ∀ᵐ x ∂volume, ∀ᶠ j in atTop, x ∈ symmDiff (A j) F ↔ x ∈ (∅ : Set (Model.X n)) := by
    filter_upwards [hae] with x hx
    filter_upwards [hx] with j hj
    simp [Set.mem_symmDiff,hj]
  have ht := bv_local_mass_tendsto (fun j => (hm j).symmDiff hf) MeasurableSet.empty ha hd
  have ho := (ENNReal.continuous_ofReal.tendsto _).comp ht
  have hn (j : ℕ) : volume (symmDiff (A j) F ∩ D) ≠ ⊤ :=
    ne_top_of_le_ne_top hd (measure_mono inter_subset_right)
  simpa only [Function.comp_def,measureReal_def,ENNReal.ofReal_toReal (hn _),
    empty_inter,measure_empty,ENNReal.toReal_zero,ENNReal.ofReal_zero] using ho

/-- Local compactness in the form used before identifying the displacement law. -/
theorem bv_compact_positive (ha : ∀ j, Model.adm m (A j))
    (hp : ∀ j, (Model.perimeter (A j)).toReal ≤ P) :
    ∃ (b : ℕ → Model.X n) (u : ℕ → ℕ) (F : Set (Model.X n)),
      let E := fun j => ((fun x => x + -b j) '' A j)
      StrictMono u ∧ Model.finitePerimeter F ∧ 0 < volume F ∧
      volume F ≤ ENNReal.ofReal m ∧ Model.perimeter F ≤ ENNReal.ofReal P ∧
      (∀ j, b j ∈ A j ∧ Model.adm m (E j)) ∧
      (∀ᵐ x ∂volume, ∀ᶠ j in atTop, x ∈ E (u j) ↔ x ∈ F) ∧
      (∀ D : Set (Model.X n), volume D ≠ ⊤ →
        Tendsto (fun j => volume (symmDiff (E (u j)) F ∩ D)) atTop (𝓝 0)) ∧
      ∀ D : Set (Model.X n), volume D ≠ ⊤ →
        Tendsto (fun j => ∫ x in D, ‖(E (u j)).indicator (fun _ => (1:ℝ)) x -
          F.indicator (fun _ => (1:ℝ)) x‖) atTop (𝓝 0) := by
  obtain ⟨b,r,c,_,hc,hb⟩ := bv_recenter ha hp
  let E := fun j => ((fun x => x + -b j) '' A j)
  have he (j : ℕ) : Model.adm m (E j) := (hb j).2.1
  obtain ⟨u,hu,hC⟩ := bv_local_cauchy he (fun j => (hb j).2.2.1)
  obtain ⟨v,F,hv,hF,hpos,_,hae,hL⟩ := bv_local_subsequence_pos hC
    (fun j => (he (u j)).2.1.1) hc (fun j => (hb (u j)).2.2.2)
  let w := u ∘ v
  have hm (j : ℕ) := (he (w j)).2.1.1
  have hper : Model.perimeter F ≤ ENNReal.ofReal P := by
    refine (perimeter_le_liminf_of_ae hF hm hae).trans ?_
    have hle (j : ℕ) : Model.perimeter (E (w j)) ≤ ENNReal.ofReal P := by
      exact (ENNReal.ofReal_toReal (he (w j)).2.1.2.ne).symm.le.trans
        (ENNReal.ofReal_le_ofReal (hb (w j)).2.2.1)
    exact liminf_le_of_frequently_le' (Eventually.of_forall hle).frequently
  have hvol : volume F ≤ ENNReal.ofReal m := by
    have h := cost_le_liminf_of_ae hF hm hae (w := fun _ => 1) measurable_const
    simpa only [setLIntegral_one,show (fun j => volume (E (w j))) =
      (fun _ => ENNReal.ofReal m) from funext (fun j => (he (w j)).2.2),liminf_const] using h
  exact ⟨b,w,F,hu.comp hv,⟨hF,hper.trans_lt ENNReal.ofReal_lt_top⟩,hpos,hvol,hper,
    fun j => ⟨(hb j).1,he j⟩,hae,local_sdiff_of_eventual hm hF hae,hL⟩

end Crossing.Contact
end
