module

public import Frontier.BVCompareMass

@[expose] public section
open Set Filter Metric MeasureTheory MeasureTheory.Measure
open scoped Topology ENNReal
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {E : Set (Model.X n)}

/-- Uniform control of how much local mass changes when the centre is perturbed. -/
theorem ball_mass_le_of_close (hE : volume E ≠ ⊤) (he : Model.finitePerimeter E)
    (r : ℝ) {x y : Model.X n} {d : ℝ} (hd : 0 < d) (hxy : dist x y < d) :
    volume.real (E ∩ ball x r) ≤ volume.real (E ∩ ball y r) + d * (Model.perimeter E).toReal := by
  let J := E ∩ ball x r
  have hJ : volume J ≠ ⊤ := ne_top_of_le_ne_top hE (measure_mono inter_subset_left)
  have hh : x-y ∈ ball (0 : Model.X n) d := by
    rwa [mem_ball_zero_iff,←dist_eq_norm]
  have hlo := (overlap_local_bound hE he hd hh hJ).1 inter_subset_left
  let A := (fun z => z - (x-y)) ⁻¹' E
  have ha : MeasurableSet A := (measurable_id.sub measurable_const) he.1
  change volume.real J - _ ≤ ∫ z in J, A.indicator (fun _ => (1:ℝ)) z at hlo
  rw [setIntegral_indicator ha,setIntegral_one_eq_measureReal] at hlo
  let T := fun z => z - (x-y)
  have hT : MeasurePreserving T volume volume := by
    simpa only [T,sub_eq_add_neg] using
      measurePreserving_add_right (volume : Measure (Model.X n)) (-(x-y))
  have hsub : J ∩ A ⊆ T ⁻¹' (E ∩ ball y r) := by
    intro z hz
    refine ⟨hz.2,?_⟩
    change dist (z - (x-y)) y < r
    rw [dist_eq_norm,show z-(x-y)-y = z-x by abel,← dist_eq_norm]
    exact hz.1.2
  have hvol : volume (T ⁻¹' (E ∩ ball y r)) = volume (E ∩ ball y r) := hT.measure_preimage (he.1.inter measurableSet_ball).nullMeasurableSet
  have hle := measureReal_mono hsub
    (hvol.trans_ne (ne_top_of_le_ne_top hE (measure_mono inter_subset_left)))
  rw [measureReal_def,measureReal_def,hvol] at hle
  exact sub_le_iff_le_add.mp (hlo.trans hle)

variable {A : ℕ → Set (Model.X n)} {m : ℝ}

/-- A common subsequence for countably many radii and centres. -/
theorem subseq_ball_mass (ha : ∀ j, Model.adm m (A j)) (r : ℕ → ℝ)
    (z : ℕ → Model.X n) :
    ∃ u : ℕ → ℕ, StrictMono u ∧ ∀ i k : ℕ, ∀ ε : ℝ, 0 < ε →
      ∃ N : ℕ, ∀ j l : ℕ, N ≤ j → N ≤ l →
        volume.real (A (u j) ∩ ball (z k) (r i)) ≤
          volume.real (A (u l) ∩ ball (z k) (r i)) + ε := by
  let f (j : ℕ) (p : ℕ × ℕ) : Icc (0:ℝ) m :=
    ⟨volume.real (A j ∩ ball (z p.2) (r p.1)),measureReal_nonneg,
      (measureReal_mono inter_subset_left ((ha j).2.2.trans_ne ENNReal.ofReal_ne_top)).trans_eq
        (by rw [measureReal_def,(ha j).2.2,ENNReal.toReal_ofReal (ha j).1.le])⟩
  obtain ⟨b,u,hu,hb⟩ := CompactSpace.tendsto_subseq f
  refine ⟨u,hu,fun i k ε hε => ?_⟩
  have ht : Tendsto (fun j => ((f (u j) (i,k)):ℝ)) atTop (𝓝 (b (i,k)).val) :=
    (continuous_subtype_val.tendsto _).comp (tendsto_pi_nhds.mp hb (i,k))
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp ht (ε/2) (by positivity)
  refine ⟨N,fun j l hj hl => ?_⟩
  have ha' := (dist_triangle_right ((f (u j) (i,k)):ℝ) ((f (u l) (i,k)):ℝ) (b (i,k)).val).trans_lt
    (show dist _ _ + dist _ _ < ε from by linarith [hN j hj,hN l hl])
  rw [Real.dist_eq] at ha'
  exact sub_le_iff_le_add'.mp (le_trans (le_abs_self _) ha'.le)

end Crossing.Contact
end
