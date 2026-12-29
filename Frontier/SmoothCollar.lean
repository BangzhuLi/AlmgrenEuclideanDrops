module

public import Frontier.EqualVolume
public import Frontier.LevelBounds

@[expose] public section

/-! Equivolume smooth approximation with a fixed inball. -/
open Set Filter MeasureTheory Metric LiMath.Analysis
open MeasureTheory.Measure
open scoped Topology ContDiff NNReal ENNReal Pointwise
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K : Set (Model.X n)} {p u x : Model.X n} {r t b : ℝ}
variable {g : Model.X n → ℝ} {v a : ℝ}

/-- One common bounded region for a sequence of exactly volume-matched
smooth bodies, the original minimizer and the target. The perimeter bound
is independent of their chart radii and principal curvatures. -/
theorem smooth_sequence_in_collar (hn : 1 ≤ n) (hv : 0 < v)
    (hg : Model.potential g) (hm : Model.convexMin g v K)
    {E : Set (Model.X n)} (he : Bornology.IsBounded E) {τ : ℝ} (hτ : 0 < τ) :
    ∃ (R : ℝ≥0) (P : ℝ) (d : ℕ → ℝ) (S : ℕ → Set (Model.X n)) (H : ℕ → Model.X n → ℝ),
      K ⊆ closedBall 0 R ∧ E ⊆ closedBall 0 R ∧
      (∀ j, 0 < d j) ∧ Tendsto d atTop (𝓝 0) ∧
      (∀ j, Model.body (S j)) ∧ (∀ j, volume (S j) = volume K) ∧
      (∀ j, S j ⊆ closedBall 0 R) ∧ (∀ j, (Model.perimeter (S j)).toReal ≤ P) ∧
      (∀ᵐ x ∂volume, ∀ᶠ j in atTop, x ∈ S j ↔ x ∈ K) ∧
      (∀ j, {x | signedSupport K x ≤ -τ} ⊆ S j ∧ S j ⊆ {x | signedSupport K x ≤ τ}) ∧
      (∀ j, ContDiff ℝ 2 (H j)) ∧
      (∀ j c, Model.stationary (fun x => c - H j x) (S j) c) ∧
      ∀ j, ∀ x ∈ frontier (S j), |H j x + g x - surfacePressure K g| ≤ d j := by
  obtain ⟨p,s,hs,hball⟩ := signed_inner_ball hn hm.1
  obtain ⟨d,_,_,_,hd,_,_,hd0,_⟩ := exists_seq_strictAnti_strictMono_tendsto (lt_min hs hτ)
  choose S H hb hvol hlo hhi hH hstat herr using
    fun j => convex_min_approx_stationary hn hv hg hm (hd j).1
  let D := {x | signedSupport K x ≤ s}
  have hD : IsCompact D := signed_sublevel_compact hn hm.1 s
  obtain ⟨T,hT⟩ := (hD.union he.isCompact_closure).exists_bound_of_continuousOn
    (continuous_id (X := Model.X n)).continuousOn
  let R : ℝ≥0 := ⟨|T|,abs_nonneg _⟩
  have hR : D ∪ closure E ⊆ closedBall (0 : Model.X n) R := by
    intro x hx
    rw [mem_closedBall,dist_zero_right]
    exact le_trans (hT x hx) (le_abs_self _)
  refine ⟨R,(volume K).toReal * (n : ℝ) / (s/2),d,S,H,?_,?_,fun j => (hd j).1,
    hd0,hb,hvol,?_,?_,signed_sandwich_ae hn hm.1 hd0 hlo hhi,?_,hH,hstat,herr⟩
  · exact fun _ hx => hR (Or.inl (((signedSupport_nonpos_iff hn hm.1).mpr hx).trans hs.le))
  · exact fun _ hx => hR (Or.inr (subset_closure hx))
  · exact fun j _ hx => hR (Or.inl (le_trans (hhi j hx) ((hd j).2.le.trans (min_le_left _ _))))
  · intro j
    have hin : closedBall p s ⊆ S j :=
      fun _ hx => hlo j (le_trans (hball hx) (neg_le_neg ((hd j).2.le.trans (min_le_left _ _))))
    simpa only [hvol j] using perimeter_bound_inball (hb j) hs hin
  · intro j
    have ht : d j ≤ τ := (hd j).2.le.trans (min_le_right _ _)
    exact ⟨fun _ hx => hlo j (le_trans hx (neg_le_neg ht)),
      fun _ hx => le_trans (hhi j hx) ht⟩

end Crossing.Contact
end
