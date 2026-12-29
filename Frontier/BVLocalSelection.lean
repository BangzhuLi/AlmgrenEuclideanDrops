module

public import Frontier.PerimeterLSC
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

@[expose] public section

/-! Local compactness of characteristic functions, Paper I §10.1.
One-sided losses along a single sequence of expanding balls are enough.
There is no tightness or finite total volume assumption. -/
open Set Filter Metric MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {E : ℕ → Set (Model.X n)} {F D : Set (Model.X n)}

/-- Borel–Cantelli only needs to discard exits from the sets. After the
last exit, membership is monotone and hence eventually constant. -/
theorem bv_ae_local_subsequence
    (hc : ∀ R ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ j k : ℕ, N ≤ j → N ≤ k →
      volume.real (closedBall (0 : Model.X n) R ∩ (E j \ E k)) ≤ ε)
    (hm : ∀ j, MeasurableSet (E j)) :
    ∃ (φ : ℕ → ℕ) (F : Set (Model.X n)), StrictMono φ ∧ MeasurableSet F ∧
      ∀ᵐ x ∂volume, ∀ᶠ j in atTop, x ∈ E (φ j) ↔ x ∈ F := by
  choose N hN using fun j : ℕ => hc j ((2:ℝ)⁻¹ ^ j) (by positivity)
  let φ : ℕ → ℕ := Nat.rec (motive := fun _ => ℕ) (N 0)
    (fun j k => max (N (j+1)) (k+1))
  have hφ : StrictMono φ := by
    apply strictMono_nat_of_lt_succ
    intro j
    exact Nat.succ_le_iff.mp (le_max_right (N (j+1)) (φ j+1))
  have hge (j : ℕ) : N j ≤ φ j := by
    cases j with
    | zero => exact le_rfl
    | succ j => exact le_max_left _ (φ j+1)
  let A := fun j : ℕ => closedBall (0 : Model.X n) j ∩ (E (φ j) \ E (φ (j+1)))
  have hA (j : ℕ) : volume (A j) ≤ (2:ℝ≥0∞)⁻¹ ^ j := by
    have hfin : volume (A j) ≠ ⊤ := measure_ne_top_of_subset inter_subset_left
      (isCompact_closedBall _ _).measure_ne_top
    have hh : volume.real (A j) ≤ (2:ℝ)⁻¹ ^ j :=
      hN j _ _ (hge j) ((hge j).trans (hφ (Nat.lt_succ_self j)).le)
    have hl := ENNReal.ofReal_le_ofReal hh
    rwa [Measure.real,ENNReal.ofReal_toReal hfin,ENNReal.ofReal_pow (by positivity),
      ENNReal.ofReal_inv_of_pos (by positivity),ENNReal.ofReal_ofNat] at hl
  have hsum : (∑' j, volume (A j)) ≠ ⊤ :=
    ne_top_of_le_ne_top (by rw [ENNReal.tsum_geometric_two]; finiteness)
      (ENNReal.tsum_le_tsum hA)
  let G := ⋃ k : ℕ, ⋂ j : ℕ, ⋂ (_ : k ≤ j), E (φ j)
  have hG (x : Model.X n) : x ∈ G ↔ ∀ᶠ j in atTop, x ∈ E (φ j) := by
    simp only [G,mem_iUnion,mem_iInter,eventually_atTop]
  refine ⟨φ,G,hφ,MeasurableSet.iUnion fun _ => MeasurableSet.iInter fun j =>
    MeasurableSet.iInter fun _ => hm (φ j),?_⟩
  filter_upwards [ae_eventually_notMem hsum] with x hx
  have hb : ∀ᶠ j : ℕ in atTop, x ∈ closedBall (0 : Model.X n) j :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (dist x 0))
  obtain ⟨m,hm'⟩ := eventually_atTop.mp (hx.and hb)
  by_cases h : x ∈ G
  · exact ((hG x).mp h).mono (fun _ hj => iff_of_true hj h)
  filter_upwards [eventually_ge_atTop m] with j hj
  refine iff_of_false ?_ h
  intro hmem
  apply h
  apply (hG x).mpr
  refine eventually_atTop.mpr ⟨j,?_⟩
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => exact hmem
  | succ k hk ih =>
    obtain ⟨hbad,hball⟩ := hm' k (hj.trans hk)
    exact Classical.byContradiction fun h' => hbad ⟨hball,ih,h'⟩

end Crossing.Contact
end
