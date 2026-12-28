import Frontier.OriginalUniform
import Frontier.NearbyGraph

/-! Uniformity includes the finite prefix of the converging sequence.
At each index fix only the source. Competitors, original graphs and
minimizing translations are universally quantified afterwards. -/
open Set Filter MeasureTheory MeasureTheory.Measure Metric LiMath.Analysis
open scoped Topology ENNReal NNReal
noncomputable section
namespace Crossing.Contact.OriginalNearby
variable {n : ℕ} {K F : Set (Model.X n)} {v c M η ρ : ℝ}

def rebase (h : OriginalNearby K v c M η)
    (lo : {z | signedSupport F z ≤ -ρ} ⊆ h.S)
    (hi : h.S ⊆ {z | signedSupport F z ≤ ρ}) : OriginalNearby F v c M ρ where
  S := h.S
  E := h.E
  f := h.f
  b := h.b
  smooth := h.smooth
  stationary := h.stationary
  convex := h.convex
  bound := h.bound
  chord := h.chord
  lower := lo
  upper := hi
  mass := h.mass
  target := h.target
  moment := h.moment
  u := h.u
  L := h.L
  supports := h.supports
  lip := h.lip
  φ := h.φ
  H := h.H
  U := h.U
  pair := h.pair

theorem uniform_sequence
    (hn : 1 ≤ n) (hv : 0 < v)
    (hk : Model.body K) {N : Model.X n → Model.X n}
    (hN : ∀ y w, Outer K y w → N y = w) (hvK : volume K = ENNReal.ofReal v)
    (hc : 0 < c) (M : ℝ) {e : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0))
    (S : ℕ → Set (Model.X n)) :
    ∃ L : ℝ, 0 < L ∧ ∀ j (h : OriginalNearby K v c M (e j)), h.S = S j →
      ∀ u, (∀ z, h.trunc u ≤ h.trunc z) → h.trunc u ≤ L * h.d := by
  obtain ⟨ρ,L,hρ,hL,ht⟩ := uniform_near hn hv hk hN hvK hc M
  obtain ⟨J,hJ⟩ := eventually_atTop.1 (he.eventually (Iic_mem_nhds hρ))
  let Good := fun (j : ℕ) (C : ℝ) =>
    ∀ h : OriginalNearby K v c M (e j), h.S = S j →
      ∀ u, (∀ z, h.trunc u ≤ h.trunc z) → h.trunc u ≤ C * h.d
  have mono (j) {C D : ℝ} (h : Good j C) (hle : C ≤ D) : Good j D := by
    intro w hw u hu
    exact (h w hw u hu).trans (mul_le_mul_of_nonneg_right hle (w.nonnegative hn))
  have each (j) : ∃ C, 0 < C ∧ Good j C := by
    by_cases h : ∃ w : OriginalNearby K v c M (e j), w.S = S j
    · obtain ⟨w,hw⟩ := h
      obtain ⟨Z,_,hZ⟩ := geometric_normal w.stationary
      obtain ⟨a,C,ha,hC,hc'⟩ := uniform_near hn hv w.stationary.1 hZ w.mass hc M
      refine ⟨C,hC,?_⟩
      intro h' hh u hu
      have heq : h'.S = w.S := hh.trans hw.symm
      have hlo : {z | signedSupport w.S z ≤ -a} ⊆ h'.S := by
        rw [heq]
        intro z hz
        exact (signedSupport_nonpos_iff hn w.stationary.1).mp (le_trans hz (neg_nonpos.mpr ha.le))
      have hhi : h'.S ⊆ {z | signedSupport w.S z ≤ a} := by
        rw [heq]
        intro z hz
        exact ((signedSupport_nonpos_iff hn w.stationary.1).mpr hz).trans ha.le
      exact hc' (h'.rebase hlo hhi) u hu
    exact ⟨1,one_pos,fun w hw => (h ⟨w,hw⟩).elim⟩
  have finite (k : ℕ) : ∃ C, 0 < C ∧ ∀ j < k, Good j C := by
    induction k with
    | zero => exact ⟨1,one_pos,fun j hj => (Nat.not_lt_zero j hj).elim⟩
    | succ k ih =>
      obtain ⟨B,hB,hb⟩ := ih
      obtain ⟨C,hC,hh⟩ := each k
      refine ⟨max B C,hB.trans_le (le_max_left _ _),?_⟩
      intro j hj
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h|rfl
      · exact mono j (hb j h) (le_max_left _ _)
      · exact mono _ hh (le_max_right _ _)
  obtain ⟨D,hD,hd⟩ := finite J
  refine ⟨max D L,hD.trans_le (le_max_left _ _),?_⟩
  intro j
  rcases lt_or_ge j J with hj|hj
  · exact mono j (hd j hj) (le_max_left _ _)
  have hle : e j ≤ ρ := hJ j hj
  refine mono j (C := L) ?_ (le_max_right _ _)
  intro w _ u hu
  exact ht (w.rebase (F := K) (ρ := ρ)
    (fun _ hz => w.lower (le_trans hz (neg_le_neg hle))) (fun _ hz => (w.upper hz).trans hle)) u hu

theorem source_excess {e : ℕ → ℝ} (w : ∀ j, OriginalNearby K v c M (e j))
    (hn : 1 ≤ n) (hk : Model.body K) (he : Tendsto e atTop (𝓝 0)) :
    Tendsto (fun j => volume.real ((w j).S \ K)) atTop (𝓝 0) := by
  obtain ⟨b,hb⟩ := he.bddAbove_range
  have hsub (j) : (w j).S ⊆ {z | signedSupport K z ≤ b} :=
    fun _ hx => le_trans ((w j).upper hx) (hb (mem_range_self j))
  have hae := signed_sandwich_ae (S := fun j => (w j).S) hn hk he
    (fun j => (w j).lower) (fun j => (w j).upper)
  have hs := collar_symmDiff_tendsto (S := fun j => (w j).S)
    hn hk (fun j => (w j).stationary.1.1) hsub hae
  have hs' : Tendsto (fun j => volume ((w j).S \ K)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hs
      (Eventually.of_forall fun _ => bot_le) (Eventually.of_forall fun _ => ?_)
    exact measure_mono (fun _ hx => Or.inl hx)
  simpa only [Measure.real,Function.comp_def,ENNReal.toReal_zero] using
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hs'

/-- Whole-sequence convergence in measure for every choice of minimizing
translation. The conclusion uses the same sign and same minimizer as the
cost, with no recentering by a second family of vectors. -/
theorem aligned_tendsto {e : ℕ → ℝ} (w : ∀ j, OriginalNearby K v c M (e j))
    (hn : 1 ≤ n) (hv : 0 < v)
    (hk : Model.body K) {N : Model.X n → Model.X n}
    (hN : ∀ y w, Outer K y w → N y = w) (hvK : volume K = ENNReal.ofReal v)
    (hc : 0 < c) (he : Tendsto e atTop (𝓝 0))
    (hd : Tendsto (fun j => (w j).d) atTop (𝓝 0))
    {u : ℕ → Model.X n} (hu : ∀ j z, (w j).trunc (u j) ≤ (w j).trunc z) :
    Tendsto (fun j => volume (symmDiff ((fun x => x + -u j) '' (w j).E) K))
      atTop (𝓝 0) := by
  let D := fun j => (fun x => x + -u j) '' (w j).E
  let T := fun j x => (w j).forward x - u j
  have hd' (j) : MeasurableSet (D j) :=
    (MeasurableEquiv.addRight (-u j)).measurableEmbedding.measurableSet_image'
      (w j).target.2.1.1
  have hv' (j) : volume (D j) = volume K :=
    (volume_translated (w j).target.2.1.1 _).trans ((w j).target.2.2.trans hvK.symm)
  have ht (j) : AEMeasurable (T j) (volume.restrict (w j).S) :=
    ((w j).measurable hn).sub aemeasurable_const
  have hp (j) : (volume.restrict (w j).S).map (T j) = volume.restrict (D j) := by
    have hq : Measurable (fun x => x + -u j) := measurable_id.add_const _
    have hY : (volume.restrict (w j).S).map (w j).forward = volume.restrict (w j).E :=
      (w j).pair.push
    exact (AEMeasurable.map_map_of_aemeasurable hq.aemeasurable ((w j).measurable hn)).symm.trans
      (by rw [hY]; exact volume_restrict_translation (w j).target.2.1.1 _)
  have hcost : Tendsto (fun j => ∫ x in (w j).S, min 1 (‖T j x - x - 0‖^2))
      atTop (𝓝 0) := by
    have hsub (j x) : T j x - x - 0 = (w j).forward x - x - u j := by
      unfold T
      abel
    simp_rw [hsub]
    obtain ⟨C,_,hC⟩ := uniform_sequence hn hv hk hN hvK hc M he
      (fun j => (w j).S)
    have hl := hd.const_mul C
    rw [mul_zero] at hl
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl
      (Eventually.of_forall fun j => integral_nonneg fun _ => le_min zero_le_one (sq_nonneg _))
      (Eventually.of_forall fun j => hC j (w j) rfl _ (hu j))
  simpa only [add_zero,image_id',D] using translated_symmDiff_tendsto_of_trunc
    (A := fun j => (w j).S) hn hk (fun j => (w j).stationary.1.1.measure_ne_top)
    hd' hv' ht hp (source_excess w hn hk he) hcost

end Crossing.Contact.OriginalNearby
end
