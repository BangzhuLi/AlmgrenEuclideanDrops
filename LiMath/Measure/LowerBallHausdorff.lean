import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.MeasureTheory.Covering.Vitali

/-!
An outer measure comparison from a pointwise lower bound on open balls.
The radii are chosen one centre at a time inside an arbitrary open superset.
Vitali selection provides disjoint balls before enlargement. We keep the selected
indices, even when the family is finite or empty, so exponent zero causes no
exception. Neither the set of good centres nor the test set needs to be Borel.
-/

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal

namespace LiMath.Measure.BallHausdorff

variable {X : Type*} [MetricSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {d : ℕ} {S : Set X} {c : ℝ}

/-- A countable cover of diameter at most ε with cost controlled by the
measure of any prescribed open neighbourhood of S. -/
theorem exists_small_cover_of_lower_ball_growth (hc : 0 < c)
    (hg : ∀ x ∈ S, ∀ᶠ r in 𝓝[>] (0 : ℝ), c * r ^ d ≤ μ.real (ball x r))
    {U : Set X} (hU : IsOpen U) (hs : S ⊆ U) {ε : ℝ} (hε : 0 < ε) :
    ∃ (u : Set X) (B : X → Set X), u.Countable ∧ S ⊆ ⋃ i : u, B i.val ∧
      (∀ i : u, ediam (B i.val) ≤ ENNReal.ofReal ε) ∧
      (∑' i : u, ediam (B i.val) ^ (d : ℝ)) ≤ ENNReal.ofReal (10 ^ d / c) * μ U := by
  have pick : ∀ x ∈ S, ∃ r : ℝ, 0 < r ∧ r < ε / 10 ∧ ball x r ⊆ U ∧
      c * r ^ d ≤ μ.real (ball x r) := by
    intro x hx
    obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds (hs hx))
    have ht : ∀ᶠ r : ℝ in 𝓝[>] 0, r ∈ Ioo 0 (min δ (ε / 10)) :=
      Ioo_mem_nhdsGT (lt_min hδ (by positivity))
    obtain ⟨r, ⟨hr, hr'⟩, hm⟩ := (ht.and (hg x hx)).exists
    obtain ⟨hrδ, hrε⟩ := lt_min_iff.mp hr'
    exact ⟨r, hr, hrε, (ball_subset_ball hrδ.le).trans hsub, hm⟩
  choose! r hr hεr hsub hm using pick
  obtain ⟨u, hu, hdis, hcov⟩ :=
    Vitali.exists_disjoint_subfamily_covering_enlargement_ball S id r (ε / 10)
      (fun x hx => (hεr x hx).le) 5 (by norm_num)
  have hcnt : u.Countable := hdis.countable_of_nonempty_interior fun x hx => by
    rw [isOpen_ball.interior_eq]
    exact ⟨x, mem_ball_self (hr x (hu hx))⟩
  let : Countable u := hcnt.to_subtype
  let B : X → Set X := fun x => ball x (5 * r x)
  have hdiam (x : X) : ediam (B x) ≤ ENNReal.ofReal (10 * r x) := by
    refine ediam_le fun y hy z hz => ?_
    rw [edist_dist]
    apply ENNReal.ofReal_le_ofReal
    have hy' : dist y x < 5 * r x := mem_ball.mp hy
    have hz' : dist z x < 5 * r x := mem_ball.mp hz
    linarith [dist_triangle_right y z x]
  refine ⟨u, B, hcnt, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨y, hy, hxy⟩ := hcov x hx
    exact mem_iUnion.mpr ⟨⟨y, hy⟩, hxy (mem_ball_self (hr x hx))⟩
  · intro i
    exact (hdiam i.val).trans (ENNReal.ofReal_le_ofReal (by linarith [hεr i.val (hu i.property)]))
  let A : u → Set X := fun i => ball i.val (r i.val)
  have hp : Pairwise (Function.onFun Disjoint A) :=
    fun i j hij => hdis i.property j.property (Subtype.val_injective.ne hij)
  calc
    _ ≤ ∑' i : u, ENNReal.ofReal (10 ^ d / c) * μ (A i) := by
      refine ENNReal.tsum_le_tsum fun i => ?_
      have hri := hr i.val (hu i.property)
      have hb := hm i.val (hu i.property)
      rw [ENNReal.rpow_natCast]
      refine (pow_le_pow_left' (hdiam i.val) d).trans ?_
      rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_toReal (measure_ne_top μ (A i)),
        ← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      calc
        (10 * r i.val) ^ d = (10 ^ d / c) * (c * r i.val ^ d) := by
          rw [mul_pow, ← mul_assoc, div_mul_cancel₀ _ hc.ne']
        _ ≤ _ := mul_le_mul_of_nonneg_left hb (by positivity)
    _ = ENNReal.ofReal (10 ^ d / c) * μ (⋃ i : u, A i) := by
      rw [ENNReal.tsum_mul_left, measure_iUnion hp (fun _ => measurableSet_ball)]
    _ ≤ _ := by
      have ha : (⋃ i : u, A i) ⊆ U := iUnion_subset fun i => hsub i.val (hu i.property)
      exact mul_le_mul_right (measure_mono ha) _

/-- A pointwise lower growth bound controls the Hausdorff measure of the
entire set of good centres, with no common radius assumption. -/
theorem hausdorff_le_of_lower_ball_growth (hc : 0 < c)
    (hg : ∀ x ∈ S, ∀ᶠ r in 𝓝[>] (0 : ℝ), c * r ^ d ≤ μ.real (ball x r)) :
    Measure.hausdorffMeasure (d : ℝ) S ≤ ENNReal.ofReal (10 ^ d / c) * μ S := by
  have hc' := (ENNReal.ofReal_pos.mpr (show 0 < 10 ^ d / c by positivity)).ne'
  apply (ENNReal.inv_mul_le_iff hc' ENNReal.ofReal_ne_top).mp
  rw [S.measure_eq_iInf_isOpen μ]
  refine le_iInf fun U => le_iInf fun hs => le_iInf fun hU => ?_
  apply (ENNReal.inv_mul_le_iff hc' ENNReal.ofReal_ne_top).mpr
  let ε : ℕ → ℝ := fun j => 1 / ((j : ℝ) + 1)
  have hε (j : ℕ) : 0 < ε j := by unfold ε; positivity
  choose u B hcB hcov hd hb using fun j => exists_small_cover_of_lower_ball_growth hc hg hU hs (hε j)
  let : ∀ j, Countable (u j) := fun j => (hcB j).to_subtype
  have ht : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have ht' : Tendsto (fun j => ENNReal.ofReal (ε j)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp ht
  refine (Measure.hausdorffMeasure_le_liminf_tsum (ι := fun j => ↥(u j)) (d : ℝ) S
    _ ht' (fun j i => B j i.val) (Eventually.of_forall hd) (Eventually.of_forall hcov)).trans ?_
  refine liminf_le_of_le (by isBoundedDefault) fun b h => ?_
  obtain ⟨j, hj⟩ := h.exists
  exact hj.trans (hb j)

/-- Localised comparison with the original outer measure on an arbitrary
test set. This includes dimension zero. -/
theorem hausdorff_inter_le_of_lower_ball_growth (hc : 0 < c)
    (hg : ∀ x ∈ S, ∀ᶠ r in 𝓝[>] (0 : ℝ), c * r ^ d ≤ μ.real (ball x r)) (T : Set X) :
    Measure.hausdorffMeasure (d : ℝ) (T ∩ S) ≤ ENNReal.ofReal (10 ^ d / c) * μ T := by
  refine (hausdorff_le_of_lower_ball_growth (μ := μ) (S := T ∩ S) (d := d) hc
    (fun x hx => hg x hx.2)).trans ?_
  exact mul_le_mul_right (measure_mono inter_subset_left) _

end LiMath.Measure.BallHausdorff
