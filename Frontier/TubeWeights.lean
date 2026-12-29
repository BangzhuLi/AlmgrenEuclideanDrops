module

public import Frontier.SlabDerivative

@[expose] public section

/-! Bounded Lipschitz profiles. No regularity of the compact base is used. -/
open Set Filter MeasureTheory Metric LiMath.Analysis
open scoped Topology ContDiff NNReal ENNReal
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K : Set (Model.X n)} {p q u x y : Model.X n} {r t a b : ℝ}

section Base
variable {Y : Type*} [MetricSpace Y] {C : Set Y}

def tubeWeight (C : Set Y) (j : ℕ) (z : Y) : ℝ := max 0 (1 - j * infDist z C)

theorem tubeWeight_bounds (C : Set Y) (j : ℕ) (z : Y) :
    0 ≤ tubeWeight C j z ∧ tubeWeight C j z ≤ 1 :=
  ⟨le_max_left ..,max_le zero_le_one (sub_le_self _ (mul_nonneg
    (Nat.cast_nonneg _) infDist_nonneg))⟩

theorem tubeWeight_lipschitz (C : Set Y) (j : ℕ) :
    LipschitzWith (j : ℝ≥0) (tubeWeight C j) := by
  suffices h : LipschitzWith (j : ℝ≥0) (fun z => 1 - j * infDist z C) from h.const_max 0
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have h := (lipschitz_infDist_pt C).dist_le_mul x y
  rw [NNReal.coe_one,one_mul,Real.dist_eq] at h
  rw [Real.dist_eq,sub_sub_sub_cancel_left,← mul_sub,abs_mul,
    abs_of_nonneg (Nat.cast_nonneg j),abs_sub_comm,NNReal.coe_natCast]
  exact mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)

theorem tubeWeight_eventually (hc : IsClosed C) (hne : C.Nonempty) (z : Y) :
    ∀ᶠ j : ℕ in atTop, tubeWeight C j z = C.indicator (fun _ => (1:ℝ)) z := by
  by_cases hz : z ∈ C
  · exact Eventually.of_forall fun j => by
      simp [tubeWeight,(hc.mem_iff_infDist_zero hne).mp hz,hz]
  · have hd : 0 < infDist z C := lt_of_le_of_ne infDist_nonneg
      (Ne.symm (mt (hc.mem_iff_infDist_zero hne).mpr hz))
    filter_upwards [tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop (1 / infDist z C))] with j hj
    rw [tubeWeight,indicator_of_notMem hz,max_eq_left (sub_nonpos.mpr ((div_le_iff₀ hd).mp hj))]
end Base

theorem tube_product_lipschitz {Y : Type*} [MetricSpace Y] {f g : Y → ℝ}
    {L M : ℝ≥0} {s : ℝ} (hf : LipschitzWith L f) (hg : LipschitzWith M g)
    (hf' : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (hg' : ∀ x, 0 ≤ g x ∧ g x ≤ s) :
    ∃ D : ℝ≥0, LipschitzWith D (fun x => f x * g x) := by
  refine ⟨M + L * Real.toNNReal s,LipschitzWith.of_dist_le_mul ?_⟩
  intro x y
  have hs := (hg' x).1.trans (hg' x).2
  have h1 := hf.dist_le_mul x y
  have h2 := hg.dist_le_mul x y
  rw [Real.dist_eq] at h1 h2
  rw [Real.dist_eq,NNReal.coe_add,NNReal.coe_mul,Real.coe_toNNReal _ hs]
  calc
    _ = |f x * (g x - g y) + (f x - f y) * g y| := by ring_nf
    _ ≤ _ := abs_add_le _ _
    _ = f x * |g x-g y| + |f x-f y| * g y := by
      rw [abs_mul,abs_mul,abs_of_nonneg (hf' x).1,abs_of_nonneg (hg' y).1]
    _ ≤ 1 * (M * dist x y) + (L * dist x y) * s :=
      add_le_add (mul_le_mul (hf' x).2 h2 (abs_nonneg _) zero_le_one)
        (mul_le_mul h1 (hg' y).2 (hg' y).1 (by positivity))
    _ = _ := by ring

theorem tube_lipschitz (hu : ‖u‖ = 1) (p : Model.X n) (hab : a < b)
    (C : Set (tangentSpace u)) (j : ℕ) :
    ∃ L : ℝ≥0, LipschitzWith L (fun x => tubeWeight C j (chartCoordinate hu (x-p)) *
      slabHeight a b (inner ℝ u (x-p))) := by
  have hsub : LipschitzWith 1 (fun x => x-p) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp [dist_eq_norm]
  have h1 := (tubeWeight_lipschitz C j).comp ((chartCoordinate hu).lipschitzWith.comp hsub)
  have h2 : LipschitzWith 1 (fun s : ℝ => s-a) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp [Real.dist_eq]
  have h3 := (((h2.const_max 0).min_const (b-a))).comp ((innerSL ℝ u).lipschitzWith.comp hsub)
  exact tube_product_lipschitz h1 h3 (fun _ => tubeWeight_bounds ..)
    (fun _ => slabHeight_bounds hab _)

end Crossing.Contact
end
