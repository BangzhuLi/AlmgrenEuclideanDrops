module

public import Frontier.BVBallMass

@[expose] public section

/-! Local compactness via countably many ball masses, with no extension
operators or boundary assumptions on the targets. -/
open Set Filter Metric MeasureTheory MeasureTheory.Measure
open scoped Topology ENNReal
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {A : ℕ → Set (Model.X n)} {m P : ℝ}

theorem bv_local_cauchy (ha : ∀ j, Model.adm m (A j))
    (hp : ∀ j, (Model.perimeter (A j)).toReal ≤ P) :
    ∃ u : ℕ → ℕ, StrictMono u ∧ ∀ (R ε : ℝ), 0 < ε → ∃ N : ℕ, ∀ j k : ℕ,
      N ≤ j → N ≤ k →
      volume.real (closedBall (0 : Model.X n) R ∩ (A (u j) \ A (u k))) ≤ ε := by
  have hP : 0 ≤ P := ENNReal.toReal_nonneg.trans (hp 0)
  have hf (j : ℕ) : volume (A j) ≠ ⊤ := (ha j).2.2.trans_ne ENNReal.ofReal_ne_top
  obtain ⟨z,hz⟩ := TopologicalSpace.exists_dense_seq (Model.X n)
  let r : ℕ → ℝ := fun i => 1 / ((i:ℝ)+1)
  obtain ⟨u,hu,hc⟩ := subseq_ball_mass ha r z
  refine ⟨u,hu,fun R ε hε => ?_⟩
  have ht : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨i,hi⟩ := (ht.eventually (gt_mem_nhds
    (show (0:ℝ) < ε/(4*(P+1)) by positivity))).exists
  have hr : 0 < r i := by unfold r; positivity
  have hi' : 4*r i*P ≤ ε := by
    have h := (lt_div_iff₀ (by positivity : 0 < 4*(P+1))).mp hi
    nlinarith
  let b := volume.real (ball (0 : Model.X n) (r i))
  have hb : 0 < b :=
    ENNReal.toReal_pos (measure_ball_pos volume (0 : Model.X n) hr).ne' measure_ball_ne_top
  let d := b / (8 * (P+1))
  have hd : 0 < d := by unfold d; positivity
  have hdp : d * P ≤ b / 8 := by
    have h : d * (8 * (P+1)) = b := div_mul_cancel₀ _ (by positivity)
    nlinarith
  let C := closedBall (0 : Model.X n) R
  obtain ⟨s,hs⟩ := (isCompact_closedBall (0 : Model.X n) R).elim_finite_subcover
    (fun k => ball (z k) d) (fun _ => isOpen_ball)
    (fun x _ => by obtain ⟨k,hk⟩ := hz.exists_dist_lt x hd; exact mem_iUnion.mpr ⟨k,hk⟩)
  let D := fun j x => volume.real (A (u j) ∩ ball x (r i))
  have he : ∀ᶠ N : ℕ in atTop, ∀ k ∈ (s : Set ℕ), ∀ j l, N ≤ j → N ≤ l →
      D j (z k) ≤ D l (z k) + b/4 := by
    rw [Filter.eventually_all_finite s.finite_toSet]
    intro k _
    obtain ⟨N,hN⟩ := hc i k (b/4) (by positivity)
    exact eventually_atTop.mpr ⟨N,fun _ h j l hj hl => hN j l (h.trans hj) (h.trans hl)⟩
  obtain ⟨N,hN⟩ := he.exists
  have hmove (j : ℕ) {x y : Model.X n} (h : dist x y < d) :
      D j x ≤ D j y + b / 8 :=
    (ball_mass_le_of_close (hf _) (ha (u j)).2.1 (r i) hd h).trans
      (add_le_add_right ((mul_le_mul_of_nonneg_left (hp _) hd.le).trans hdp) _)
  refine ⟨N,fun j l hj hl => ?_⟩
  let J := C ∩ (A (u j) \ A (u l))
  have hm : MeasurableSet J :=
    measurableSet_closedBall.inter ((ha _).2.1.1.diff (ha _).2.1.1)
  have hJ : J ⊆ A (u j) \ A (u l) := inter_subset_right
  refine (local_defect_le (hf _) (ha _).2.1 (hf _) (ha _).2.1 hr hJ hm ?_).trans ?_
  · intro x hx
    obtain ⟨k,hk⟩ := mem_iUnion.mp (hs hx.1)
    obtain ⟨hks,hxk⟩ := mem_iUnion.mp hk
    change D j x ≤ D l x + b / 2
    have hx' : dist x (z k) < d := hxk
    linarith only [hmove j hx',hN k hks j l hj hl,hmove l (show dist (z k) x < d by rwa [dist_comm])]
  · have h := mul_le_mul_of_nonneg_left (add_le_add (hp (u j)) (hp (u l))) (show 0 ≤ 2*r i by positivity)
    linarith

end Crossing.Contact
end
