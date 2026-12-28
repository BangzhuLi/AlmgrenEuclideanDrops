import Frontier.AsymTransfer
import Frontier.BudgetSequence
import Frontier.GapIdentity
import Frontier.FixedDefect

/-! A violation of a fixed square estimate persists in a transport graph
with bounded target and source in any prescribed collar. -/
open Set Filter MeasureTheory Metric LiMath.Analysis
open scoped Topology ENNReal
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K E : Set (Model.X n)} {g : Model.X n → ℝ} {v c τ : ℝ}

/-- The common bounded set can be chosen after fixing a collar. -/
theorem collar_symmDiff_tendsto {S : ℕ → Set (Model.X n)} (hn : 1 ≤ n)
    (hk : Model.body K) (hs : ∀ j, IsCompact (S j))
    (hsub : ∀ j, S j ⊆ {z | signedSupport K z ≤ τ})
    (hae : ∀ᵐ x ∂volume, ∀ᶠ j in atTop, x ∈ S j ↔ x ∈ K) :
    Tendsto (fun j => volume (symmDiff (S j) K)) atTop (𝓝 0) := by
  let B := {z | signedSupport K z ≤ τ} ∪ K
  have hB : IsCompact B := (signed_sublevel_compact hn hk τ).union hk.1
  let D := fun j => symmDiff (S j) K
  have hD (j : ℕ) : MeasurableSet (D j) := (hs j).measurableSet.symmDiff hk.1.measurableSet
  have hm (j : ℕ) : Measurable ((D j).indicator (1 : Model.X n → ℝ≥0∞)) :=
    measurable_const.indicator (hD j)
  have hb (j : ℕ) : (D j).indicator (1 : Model.X n → ℝ≥0∞) ≤ᵐ[volume] B.indicator 1 := by
    have h : D j ⊆ B := symmDiff_subset_union.trans (union_subset (Subset.trans (hsub j) subset_union_left) subset_union_right)
    apply Eventually.of_forall
    intro x
    by_cases hx : x ∈ D j
    · rw [indicator_of_mem hx, indicator_of_mem (h hx)]
    · rw [indicator_of_notMem hx]
      exact bot_le
  have hf : (∫⁻ x, B.indicator (1 : Model.X n → ℝ≥0∞) x) ≠ ⊤ := by
    rw [lintegral_indicator_one hB.measurableSet]
    exact hB.measure_lt_top.ne
  have ha : ∀ᵐ x ∂volume, Tendsto (fun j => (D j).indicator (1 : Model.X n → ℝ≥0∞) x)
      atTop (𝓝 0) := by
    filter_upwards [hae] with x hx
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hx] with j hj
    have h : x ∉ D j := by simp [D,mem_symmDiff,hj]
    exact (indicator_of_notMem h _).symm
  have ht := tendsto_lintegral_of_dominated_convergence (f := fun _ => 0)
    (B.indicator 1) hm hb hf ha
  simpa only [lintegral_indicator_one (hD _),lintegral_const,zero_mul] using ht

/-- A strictly smaller shape gap gives an actual small loss for a single
transport realization. The coefficient is unchanged and the target is bounded. -/
theorem exists_defect_of_gap_lt (hn : 2 ≤ n) (hv : 0 < v) (hg : Model.potential g)
    (hm : Model.convexMin g v K) (he : Model.adm v E) (hfin : Model.energy g E < ⊤)
    (hc : 0 < c) (hgap : Model.gap g K E < c * (Model.asymmetry K E)^2) (hτ : 0 < τ) :
    ∃ (S F : Set (Model.X n)) (d : ℝ),
      Model.body S ∧ volume S = volume K ∧
      {z | signedSupport K z ≤ -τ} ⊆ S ∧ S ⊆ {z | signedSupport K z ≤ τ} ∧
      Bornology.IsBounded F ∧ Model.adm v F ∧ DefectRealized S F d ∧
      0 ≤ d ∧ 0 < Model.asymmetry S F ∧ d < c * (Model.asymmetry S F)^2 := by
  have hK := (convex_min_global hn hv hg hm).1.2.1
  have hbud := (energy_gap_identity hg hm.1.1 hK he.2.1 (he.2.2.trans hm.2.1.symm) hfin).ge
  obtain ⟨η,R,P,S,f,hη,_,hp,hj,hae,ht⟩ :=
    budget_defect_sequence hn hv hg hm he hfin hbud hτ 0
  let F := fun j => (E ∩ closedBall 0 (R j)) ∪ P j
  have hs (j : ℕ) : IsCompact (S j) := (hj j).2.2.2.1.1
  have hu (j : ℕ) : S j ⊆ {z | signedSupport K z ≤ τ} :=
    fun _ hz => le_trans ((hj j).2.2.2.2.2.2.1 hz) (hj j).2.1.le
  have hf (j : ℕ) : volume (F j) ≠ ⊤ := ((hp j).adm he).2.2.trans_ne ENNReal.ofReal_ne_top
  have hlim := asymmetry_tendsto hm.1.1 hs (he.2.2.trans_ne ENNReal.ofReal_ne_top) hf
    ht (collar_symmDiff_tendsto (by omega : 1 ≤ n) hm.1 hs hu hae)
  have hl : Tendsto (fun j => Model.gap g K E + 3 * η j) atTop (𝓝 (Model.gap g K E)) := by
    simpa only [mul_zero,add_zero] using (hη.const_mul 3).const_add (Model.gap g K E)
  have hr := (hlim.pow 2).const_mul c
  obtain ⟨b,hb,hb'⟩ := exists_between hgap
  obtain ⟨j,hlj,hrj⟩ := ((hl.eventually (gt_mem_nhds hb)).and
    (hr.eventually (lt_mem_nhds hb'))).exists
  obtain ⟨_,hηj,_,hS,hvol,hlo,_,hd,hsmall⟩ := hj j
  have hsmall' : f j < c * (Model.asymmetry (S j) (F j))^2 := hsmall.trans (hlj.trans hrj)
  have hn' := realized_nonneg hd
  have hp' : 0 < (Model.asymmetry (S j) (F j))^2 :=
    (mul_pos_iff_of_pos_left hc).mp (hn'.trans_lt hsmall')
  have hp'' : 0 < Model.asymmetry (S j) (F j) := by
    refine lt_of_le_of_ne (asymmetry_nonneg _ _) ?_
    intro hzero
    rw [← hzero, zero_pow (by decide : (2:ℕ) ≠ 0)] at hp'
    exact (lt_irrefl _ hp')
  exact ⟨S j,F j,f j,hS,hvol,(fun z hz => hlo (le_trans hz (neg_le_neg hηj.le))),
    hu j,(hp j).bound,(hp j).adm he,hd,hn',hp'',hsmall'⟩

end Crossing.Contact
end
