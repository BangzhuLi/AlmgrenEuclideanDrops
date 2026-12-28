import Frontier.AlignmentTransfer
import Frontier.EnvelopeCluster
import Frontier.HausdorffVolume

/-! Family quantifiers and the actual centered expressions of Paper I 11.1. -/
open Set Filter MeasureTheory Metric
open scoped Topology ENNReal
noncomputable section
namespace Crossing.Contact.Alignment
variable {n : ℕ} {K E : Set (Model.X n)} {μ : Measure (Model.X n)}
    {Y : Model.X n → Model.X n} {v M L : ℝ} {S : ℕ → Set (Model.X n)}

/-- Exact recentering of all four terms, including the pushforward of
the finite spatial measure. -/
theorem centered (hn : 1 ≤ n) (hk : Model.body K) (he : MeasurableSet E)
    (Y : Model.X n → Model.X n) (μ : Measure (Model.X n)) (u : Model.X n) :
    let F := (fun y => y-u) '' E
    total K E Y μ u = (∫ x in K, min 1 (‖Y x - x - u‖ ^ 2)) +
      volume.real (symmDiff F K) ^ 2 +
      (∫ y, (min 1 (infDist y (frontier K))) ^ 2 ∂μ.map (fun y => y-u)) +
      ∫ y in symmDiff F K, min 1 (infDist y (frontier K)) := by
  intro F
  rw [total, mass_eq hk.1.measurableSet he, boundary_eq hn hk, layer_eq hn hk he]
  rfl

/-- Uniform inradius over the whole sequence. The finitely many initial
centers may vary, and need not lie in the limiting interior. -/
theorem family_inball (hk : Model.body K) (hs : ∀ j, Model.body (S j))
    (hhaus : Tendsto (fun j => hausdorffDist (S j) K) atTop (𝓝 0)) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ ∀ j, ∃ p, closedBall p r ⊆ S j := by
  obtain ⟨x,hx⟩ := hk.2.2
  obtain ⟨R,hR,hsub⟩ := hausdorff_moving_inball hk hs hhaus hx tendsto_const_nhds
  obtain ⟨N,hN⟩ := eventually_atTop.1 hsub
  have hfin (m : ℕ) : ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ r ≤ R ∧
      ∀ j < m, ∃ p, closedBall p r ⊆ S j := by
    induction m with
    | zero =>
      exact ⟨min 1 R,lt_min zero_lt_one hR,min_le_left _ _,min_le_right _ _,
        fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
    | succ m ih =>
      obtain ⟨r,hr,hr',hrR,hi⟩ := ih
      obtain ⟨y,hy⟩ := (hs m).2.2
      obtain ⟨a,ha,ha'⟩ := nhds_basis_closedBall.mem_iff.mp
        (mem_interior_iff_mem_nhds.mp hy)
      refine ⟨min r a,lt_min hr ha,(min_le_left _ _).trans hr',
        (min_le_left _ _).trans hrR,?_⟩
      intro j hj
      rcases (Nat.le_of_lt_succ hj).eq_or_lt with h | h
      · subst j
        exact ⟨y,(closedBall_subset_closedBall (min_le_right _ _)).trans ha'⟩
      obtain ⟨p,hp⟩ := hi j h
      exact ⟨p,(closedBall_subset_closedBall (min_le_left _ _)).trans hp⟩
  obtain ⟨r,hr,hr',hrR,hi⟩ := hfin N
  refine ⟨r,hr,hr',fun j => ?_⟩
  rcases lt_or_ge j N with hj|hj
  · exact hi j hj
  exact ⟨x,(closedBall_subset_closedBall hrR).trans (hN j hj)⟩

/-- One constant before the index, the target, the graph and the measure.
Only the three terms at one translation are required, without a bound for
the symmetric difference or any displacement at another translation. -/
theorem family (hn : 1 ≤ n) (hk : Model.body K) (hs : ∀ j, Model.body (S j))
    (hhaus : Tendsto (fun j => hausdorffDist (S j) K) atTop (𝓝 0))
    (hv : 0 < v) (hvol : ∀ j, volume.real (S j) = v) (hM : 0 ≤ M) (hL : 0 ≤ L) :
    ∃ C : ℝ, 0 < C ∧ ∀ j (E : Set (Model.X n)) (Y : Model.X n → Model.X n)
      (μ : Measure (Model.X n)) [IsFiniteMeasure μ] (δ : ℝ),
      MeasurableSet E → volume E = volume (S j) → AEMeasurable Y (volume.restrict (S j)) →
      0 ≤ δ → μ.real univ ≤ δ + M * (v + δ) →
      (∃ t, cost (S j) Y t + boundary (S j) μ t + layer (S j) E t ≤ L * δ) →
      (∃ u, ∀ z, cost (S j) Y u ≤ cost (S j) Y z) ∧
      ∀ u, (∀ z, cost (S j) Y u ≤ cost (S j) Y z) →
        total (S j) E Y μ u ≤ C * δ := by
  obtain ⟨r,hr,hr',hball⟩ := family_inball hk hs hhaus
  have hf : 0 ≤ full n v r L := by unfold full; positivity
  refine ⟨_,transfer_pos n hv hr hM hf,?_⟩
  intro j E Y μ _ δ he hE hy hd hμ ht
  obtain ⟨p,hp⟩ := hball j
  exact ⟨cost_minimum (hs j).1.measure_ne_top hy,
    all_minimizers hn (hs j) hv (hvol j) hr hr' hp he hE hy hd hM hμ ht⟩

/-- Convergence along the original sequence, with precisely the shifts
used in the layer estimate. Only an eventual estimate is needed. -/
theorem centered_convergence (hk : Model.body K) (hs : ∀ j, Model.body (S j))
    (hhaus : Tendsto (fun j => hausdorffDist (S j) K) atTop (𝓝 0))
    {F : ℕ → Set (Model.X n)} {T : ℕ → Model.X n → Model.X n}
    {ν : ℕ → Measure (Model.X n)} {δ : ℕ → ℝ} {u : ℕ → Model.X n}
    {C : ℝ} (he : ∀ j, MeasurableSet (F j)) (hf : ∀ j, volume (F j) ≠ ⊤)
    (hd : Tendsto δ atTop (𝓝 0))
    (ht : ∀ᶠ j in atTop, total (S j) (F j) (T j) (ν j) (u j) ≤ C * δ j) :
    Tendsto (fun j => volume (symmDiff ((fun x => x-u j) '' F j) K)) atTop (𝓝 0) := by
  let A := fun j => (fun x => x-u j) '' F j
  have hA (j) : volume (A j) ≠ ⊤ := by
    simpa only [A,sub_eq_add_neg] using (volume_translated (he j) (-u j)).trans_ne (hf j)
  have hS := symmDiff_of_hausdorff hk.1 (hk.2.2.mono interior_subset) hk.2.1
    (fun j => (hs j).1) (fun j => (hs j).2.2.mono interior_subset) (fun j => (hs j).2.1) hhaus
  have hS' : Tendsto (fun j => volume.real (symmDiff (S j) K)) atTop (𝓝 0) := by
    simpa only [Measure.real,Function.comp_def,ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hS
  have hδ := hd.const_mul C
  rw [mul_zero] at hδ
  have hm : Tendsto (fun j => volume.real (symmDiff (A j) (S j))) atTop (𝓝 0) := by
    refine tendsto_order.mpr ⟨fun _ h => Eventually.of_forall
      (fun _ => h.trans_le measureReal_nonneg),?_⟩
    intro b hb
    filter_upwards [ht,hδ.eventually (gt_mem_nhds (pow_pos hb 2))] with j hj hj'
    change volume.real (symmDiff (A j) (S j)) < b
    rw [show volume.real (symmDiff (A j) (S j)) = mass (S j) (F j) (u j) from
      (mass_eq (hs j).1.measurableSet (he j) (u j)).symm]
    by_contra! h
    have ha := pow_le_pow_left₀ hb.le h 2
    unfold total at hj
    linarith only [ha,hj,hj',cost_nonneg (S j) (T j) (u j),
      boundary_nonneg (S j) (ν j) (u j),layer_nonneg (S j) (F j) (u j)]
  have hlim := hm.add hS'
  rw [add_zero] at hlim
  have h' : Tendsto (fun j => volume.real (symmDiff (A j) K)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun _ => measureReal_nonneg) (Eventually.of_forall fun j => ?_)
    exact measureReal_symmDiff_le K (hA j) (hs j).1.measure_ne_top
  have htop := ENNReal.tendsto_ofReal h'
  rw [ENNReal.ofReal_zero] at htop
  refine htop.congr' (Eventually.of_forall fun j => ENNReal.ofReal_toReal ?_)
  exact ne_top_of_le_ne_top (measure_union_lt_top
    (lt_top_iff_ne_top.mpr (hA j)) hk.1.measure_lt_top).ne (measure_mono symmDiff_subset_union)

end Crossing.Contact.Alignment
