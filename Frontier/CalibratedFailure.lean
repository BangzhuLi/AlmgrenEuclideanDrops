module

public import Frontier.OuterSequence
public import Frontier.CalibratedChoice
public import Frontier.CalibratedPotential

@[expose] public section

/-! Rechoose the source and loss of a square-rate obstruction, retaining
every competitor, asymmetry, gap, and tolerance. All extra geometry and
both transport identities refer to the same newly selected source. -/
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff NNReal ENNReal
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K : Set (Model.X n)} {g : Model.X n → ℝ} {v : ℝ}
  {E S : ℕ → Set (Model.X n)} {d η ε : ℕ → ℝ}

/-- Simultaneous witness. The C² field H encodes the exact boundary
curvature. The auxiliary convex q need not be continuous at the frontier.
It is used only for the stationary trace estimate, never for the energy. -/
structure CalibratedFailure (g : Model.X n → ℝ) (v : ℝ) (K : Set (Model.X n))
    (E S : ℕ → Set (Model.X n)) (d η ε : ℕ → ℝ) where
  failure : SquareFailure g v K E S d η ε
  p : Model.X n
  a : ℝ
  r : ℝ
  apos : 0 < a
  rpos : 0 < r
  inball : ∀ j, closedBall p a ⊆ S j
  outer : ∀ j, S j ⊆ closedBall 0 r
  τ : ℕ → ℝ
  small : ∀ j, τ j ≤ η j
  unit : ∀ j, τ j ≤ 1
  graph : ∀ j, CalibratedGraph (S j) (E j) (d j) (τ j)
  H : ℕ → Model.X n → ℝ
  smooth : ∀ j, ContDiff ℝ 2 (H j)
  law : ∀ j b, Model.stationary (fun x => b - H j x) (S j) b
  residual : ∀ j x, x ∈ frontier (S j) → |H j x + g x - surfacePressure K g| ≤ τ j
  q : ℕ → Model.X n → ℝ
  M : ℝ
  stationary : ∀ j, StationaryGeometry (q j) (S j) (surfacePressure K g)
  convex : ∀ j, ConvexOn ℝ (S j) (q j)
  boundary : ∀ j x, x ∈ frontier (S j) → q j x = surfacePressure K g - H j x
  near : ∀ j x, |q j x - g x| ≤ τ j
  bound : ∀ j y, y ∈ S j → surfacePressure K g - q j y ≤ M

theorem CalibratedFailure.scale_limit (h : CalibratedFailure g v K E S d η ε) :
    Tendsto (fun j => (h.graph j).δ) atTop (𝓝 0) :=
  squeeze_zero (fun j => (h.graph j).positive.le)
    (fun j => (h.graph j).scale.trans (h.small j)) h.failure.limit

theorem CalibratedFailure.cost_limit (h : CalibratedFailure g v K E S d η ε) :
    Tendsto (fun j => ((h.graph j).L : ℝ) * (h.graph j).δ^2) atTop (𝓝 0) :=
  squeeze_zero (fun j => mul_nonneg (h.graph j).L.coe_nonneg (sq_nonneg _))
    (fun j => (h.graph j).cost.trans (h.small j)) h.failure.limit

/-- The optional property Q is supplied before choosing any competitor's
transport. In particular a common support gap can be passed through here
when available for the smoothing family. -/
theorem SquareFailure.calibrate_with (h : SquareFailure g v K E S d η ε)
    (hn : 1 ≤ n) (hg : Model.potential g) (hm : Model.convexMin g v K)
    {Q : Set (Model.X n) → Prop} (hsup : SmoothSupply g K Q) :
    ∃ S' d', Nonempty (CalibratedFailure g v K E S' d' η ε) ∧ ∀ j, Q (S' j) := by
  obtain ⟨p,s,hs,hball⟩ := signed_inner_ball hn hm.1
  obtain ⟨R,hR⟩ := (signed_sublevel_compact hn hm.1 s).exists_bound_of_continuousOn
    (continuous_id (X := Model.X n)).continuousOn
  let τ (j : ℕ) := min (η j) (min s 1)
  have hτ (j) : 0 < τ j :=
    lt_min ((h.bounds j).1.trans_lt (h.bounds j).2) (lt_min hs zero_lt_one)
  have hη (j) : τ j ≤ η j := min_le_left _ _
  have hτs (j) : τ j ≤ s := (min_le_right _ _).trans (min_le_left _ _)
  have hτ1 (j) : τ j ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  have hvol (j) := (h.target j).2.2.trans hm.2.1.symm
  have hi (j) : IntegrableOn id (E j) :=
    (continuous_id.continuousOn.integrableOn_compact
      (h.bounded j).isCompact_closure).mono_set subset_closure
  choose S' d' H hb hm' hlo hhi hQ hH hstat herr hgr hd using fun j =>
    exists_small_calibrated_defect hn hm.1 hg hsup (h.bounded j) (h.target j).2.1
      (hvol j) (hτ j) (h.gap j)
      ((gap_le_iff_forall_couplings hg.1 hm.1.1 (h.target j).2.1.1
        (hvol j) (hi j)).mp le_rfl)
  let w (j) := Classical.choice (hgr j)
  have hd0 (j) := realized_nonneg (w j).realized
  have hnew : SquareFailure g v K E S' d' η ε :=
    ⟨h.small,h.positive,h.width,h.limit,squeeze_zero hd0 (fun j => (hd j).le) h.limit,
      h.target,h.bounded,h.perimeter,h.asymm,h.gap,hb,hm',
      fun j _ hx => hlo j (le_trans hx (neg_le_neg (hη j))),
      fun j _ hx => le_trans (hhi j hx) (hη j),
      fun j => (w j).realized,fun j => ⟨hd0 j,hd j⟩⟩
  let b := surfacePressure K g
  have hnear (j) (x) (hx : x ∈ frontier (S' j)) : |b - H j x - g x| ≤ τ j := by
    rw [show b - H j x - g x = -(H j x + g x - surfacePressure K g) by unfold b; ring,
      abs_neg]
    exact herr j x hx
  choose q hq hcv hfr hclose using fun j =>
    stationary_convex_boundary_extension (stationary_geometry (hstat j b)) hg.1
      (hτ j).le (hnear j)
  obtain ⟨m,hm0⟩ := potential_bddBelow hg
  refine ⟨S',d',⟨⟨hnew,p,s,|R|+1,hs,by positivity,?_,?_,τ,hη,hτ1,w,H,hH,hstat,herr,
    q,b-m+1,hq,hcv,hfr,hclose,?_⟩⟩,hQ⟩
  · exact fun j z hz => hlo j (le_trans (hball hz) (neg_le_neg (hτs j)))
  · intro j z hz
    rw [mem_closedBall,dist_zero_right]
    exact le_trans (hR z (le_trans (hhi j hz) (hτs j)))
      ((le_abs_self R).trans (le_add_of_nonneg_right zero_le_one))
  · intro j y _
    have hlow : m ≤ g y := hm0 (mem_range_self y)
    change b - q j y ≤ b - m + 1
    linarith only [hlow,(abs_le.mp (hclose j y)).1,hτ1 j]

/-- No extra geometric assumption is needed for calibration itself. -/
theorem SquareFailure.calibrate (h : SquareFailure g v K E S d η ε)
    (hn : 1 ≤ n) (hv : 0 < v) (hg : Model.potential g) (hm : Model.convexMin g v K) :
    ∃ S' d', Nonempty (CalibratedFailure g v K E S' d' η ε) := by
  obtain ⟨S',d',h',_⟩ := h.calibrate_with hn hg hm (convex_min_smooth_supply hn hv hg hm)
  exact ⟨S',d',h'⟩

theorem calibrated_failure_of_no_constant
    (hn : 2 ≤ n) (hv : 0 < v) (hg : Model.potential g) (hm : Model.convexMin g v K)
    (h : ¬ ∃ c : ℝ, 0 < c ∧ ∀ E, MeasurableSet E → volume E = ENNReal.ofReal v →
      Model.energy g K + (Model.bregman g K E : EReal) +
        ((c * (Model.asymmetry K E)^2 : ℝ) : EReal) ≤ Model.energy g E) :
    ∃ E S d η ε, Nonempty (CalibratedFailure g v K E S d η ε) := by
  obtain ⟨E,S,d,η,ε,hf⟩ := square_failure_of_no_constant hn hv hg hm h
  obtain ⟨S',d',h'⟩ := hf.calibrate (by omega : 1 ≤ n) hv hg hm
  exact ⟨E,S',d',η,ε,h'⟩

end Crossing.Contact
end
