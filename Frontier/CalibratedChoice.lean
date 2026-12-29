module

public import Frontier.CalibratedDefect
public import Frontier.SmallDefect

@[expose] public section

/-! A joint choice for exact-volume smoothing, retaining both the
approximate curvature equation and the calibrated graph. -/
open Set Filter MeasureTheory Metric LiMath.Analysis
open MeasureTheory.Measure
open scoped Topology ContDiff NNReal ENNReal Pointwise
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K E : Set (Model.X n)} {g : Model.X n → ℝ}
  {Q : Set (Model.X n) → Prop}

/-- An optional geometric property of the *same* approximants. The supply
depends on neither a competitor nor a transport, and has no cost condition.
The trivial property already follows from the L29 level construction. -/
def SmoothSupply (g : Model.X n → ℝ) (K : Set (Model.X n))
    (Q : Set (Model.X n) → Prop) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (S : Set (Model.X n)) (H : Model.X n → ℝ),
    Model.body S ∧ volume S = volume K ∧
    {x | signedSupport K x ≤ -ε} ⊆ S ∧ S ⊆ {x | signedSupport K x ≤ ε} ∧
    ContDiff ℝ 2 H ∧ (∀ b, Model.stationary (fun x => b - H x) S b) ∧
    (∀ x ∈ frontier S, |H x + g x - surfacePressure K g| ≤ ε) ∧ Q S

theorem convex_min_smooth_supply {v : ℝ} (hn : 1 ≤ n) (hv : 0 < v)
    (hg : Model.potential g) (hm : Model.convexMin g v K) :
    SmoothSupply g K (fun _ => True) := by
  intro ε hε
  obtain ⟨S,H,hb,hm',hl,hu,hH,hs,he⟩ := convex_min_approx_stationary hn hv hg hm hε
  exact ⟨S,H,hb,hm',hl,hu,hH,hs,he,trivial⟩

/-- L29 smooth_sequence_in_collar with a retained property and tolerance. -/
theorem smooth_sequence_in_collar_with (hn : 1 ≤ n) (hk : Model.body K)
    (hsup : SmoothSupply g K Q)
    {E : Set (Model.X n)} (he : Bornology.IsBounded E) {τ : ℝ} (hτ : 0 < τ) :
    ∃ (R : ℝ≥0) (P : ℝ) (d : ℕ → ℝ) (S : ℕ → Set (Model.X n)) (H : ℕ → Model.X n → ℝ),
      K ⊆ closedBall 0 R ∧ E ⊆ closedBall 0 R ∧
      (∀ j, 0 < d j) ∧ (∀ j, d j ≤ τ) ∧ Tendsto d atTop (𝓝 0) ∧
      (∀ j, Model.body (S j)) ∧ (∀ j, volume (S j) = volume K) ∧
      (∀ j, S j ⊆ closedBall 0 R) ∧ (∀ j, (Model.perimeter (S j)).toReal ≤ P) ∧
      (∀ᵐ x ∂volume, ∀ᶠ j in atTop, x ∈ S j ↔ x ∈ K) ∧
      (∀ j, {x | signedSupport K x ≤ -τ} ⊆ S j ∧ S j ⊆ {x | signedSupport K x ≤ τ}) ∧
      (∀ j, Q (S j)) ∧ (∀ j, ContDiff ℝ 2 (H j)) ∧
      (∀ j c, Model.stationary (fun x => c - H j x) (S j) c) ∧
      ∀ j, ∀ x ∈ frontier (S j), |H j x + g x - surfacePressure K g| ≤ d j := by
  obtain ⟨p,s,hs,hball⟩ := signed_inner_ball hn hk
  obtain ⟨d,_,_,_,hd,_,_,hd0,_⟩ := exists_seq_strictAnti_strictMono_tendsto (lt_min hs hτ)
  choose S H hb hvol hlo hhi hH hstat herr hQ using fun j => hsup _ (hd j).1
  let D := {x | signedSupport K x ≤ s}
  have hD : IsCompact D := signed_sublevel_compact hn hk s
  obtain ⟨T,hT⟩ := (hD.union he.isCompact_closure).exists_bound_of_continuousOn
    (continuous_id (X := Model.X n)).continuousOn
  let R : ℝ≥0 := ⟨|T|,abs_nonneg _⟩
  have hR : D ∪ closure E ⊆ closedBall (0 : Model.X n) R := by
    intro x hx
    rw [mem_closedBall,dist_zero_right]
    exact le_trans (hT x hx) (le_abs_self _)
  refine ⟨R,(volume K).toReal * (n : ℝ) / (s/2),d,S,H,?_,?_,fun j => (hd j).1,
    fun j => (hd j).2.le.trans (min_le_right _ _),hd0,hb,hvol,?_,?_,signed_sandwich_ae hn hk hd0 hlo hhi,?_,hQ,hH,hstat,herr⟩
  · exact fun _ hx => hR (Or.inl (((signedSupport_nonpos_iff hn hk).mpr hx).trans hs.le))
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

/-- Strengthening of L29 exists_small_defect. The curvature error, the
collar width and the graph calibration share just one arbitrary budget.
The required strict cost upper bound is independent of this budget. -/
theorem exists_small_calibrated_defect (hn : 1 ≤ n) (hk : Model.body K)
    (hg : Model.potential g) (hsup : SmoothSupply g K Q)
    (he : Bornology.IsBounded E) (hf : Model.finitePerimeter E) (hw : volume E = volume K)
    {τ c b : ℝ} (hτ : 0 < τ) (hc0 : c < b)
    (hu : ∀ π, Model.coupling K E π →
      (Model.perimeter E).toReal - (Model.perimeter K).toReal +
        (∫ z, Model.linearCost g z ∂π) ≤ c) :
    ∃ (S : Set (Model.X n)) (d : ℝ) (H : Model.X n → ℝ), Model.body S ∧ volume S = volume K ∧
      {x | signedSupport K x ≤ -τ} ⊆ S ∧ S ⊆ {x | signedSupport K x ≤ τ} ∧
      Q S ∧ ContDiff ℝ 2 H ∧ (∀ a, Model.stationary (fun x => a - H x) S a) ∧
      (∀ x ∈ frontier S, |H x + g x - surfacePressure K g| ≤ τ) ∧
      Nonempty (CalibratedGraph S E d τ) ∧ d < b := by
  obtain ⟨R,P,d,S,H,hK,hE,hd,hbound,hd0,hb,hvol,hsub,hP,hae,hcover,hQ,hH,hstat,herr⟩ :=
    smooth_sequence_in_collar_with hn hk hsup he hτ
  choose G hG hc hGg using fun j => smooth_local_potential hg R.coe_nonneg (hd j)
  choose π w hπ hreal hplan using fun j => calibrated_defect_plan hτ hn he hf
    (hw.trans (hvol j).symm) (hstat j (surfacePressure K g)) (hH j) (hsub j) hE
      (hP j) (hd j) (herr j) (hG j) (hc j) (hGg j)
  by_contra h
  have hlarge (j : ℕ) : b ≤ w j := le_of_not_gt fun hj =>
    h ⟨S j,w j,H j,hb j,hvol j,(hcover j).1,(hcover j).2,hQ j,hH j,hstat j,
      fun x hx => (herr j x hx).trans (hbound j),hreal j,hj⟩
  have hD := isCompact_closedBall (0 : Model.X n) (R:ℝ)
  have hs := fun j => (hb j).1.measurableSet
  obtain ⟨ν,l,hl',hl,ht⟩ := compact_varying_couplings hD he hf.1 hs hsub hπ
  have hν := coupling_moving_limit hD hk.1 he hs hsub hae hπ hl ht
  have hcont : Continuous g := continuousOn_univ.mp (hg.1.continuousOn isOpen_univ)
  have hsec (t : ℝ) (ht' : t ∈ Ioc (0:ℝ) 1) :
      (Model.perimeter K).toReal - ((Model.perimeter E).toReal - b) ≤
        ∫ z, secantCost g t z ∂ν.toMeasure := by
    let e := fun j => (1 + 8*P*(R:ℝ))*d j + 2*d j/t * (volume E).toReal
    have hlim : Tendsto e atTop (𝓝 0) := by
      simpa only [mul_zero, zero_div, zero_mul, add_zero] using
        (hd0.const_mul ((1 + 8*P*(R:ℝ)))).add (((hd0.const_mul 2).div_const t).mul_const
          (volume E).toReal)
    refine varying_comparison hD hk.1 hK he hf.1 hb hsub hae hπ hν hl ht
      (continuous_secantCost hcont t) hlim ?_
    intro j
    have hh := integral_linearCost_le_secantCost hcont (hG j) (hc j) (hGg j)
      ht' (hsub j) hE (hπ j)
    unfold e
    linarith only [hplan j,hh,hlarge j]
  obtain ⟨_,hcost⟩ := secantCost_to_linear hg hK hE hν hsec
  linarith only [hcost,hc0,hu _ hν]

end Crossing.Contact
end
