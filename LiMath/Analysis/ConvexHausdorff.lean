module

public import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Tactic.Linarith

@[expose] public section

open Set Filter MeasureTheory Metric
open scoped Topology ENNReal
noncomputable section
namespace LiMath.Analysis
variable {V : Type*} [NormedAddCommGroup V]
variable {K S : Set V} {x : V} {E : ℕ → Set V}

/-- A point outside a compact limit is eventually absent. Nonemptiness
excludes the convention that real Hausdorff distance to the empty set is zero. -/
theorem eventually_notMem_of_hausdorff (hk : IsCompact K) (hnk : K.Nonempty)
    (he : ∀ j, IsCompact (E j)) (hn : ∀ j, (E j).Nonempty)
    (hd : Tendsto (fun j => hausdorffDist (E j) K) atTop (𝓝 0))
    (hx : x ∉ K) : ∀ᶠ j in atTop, x ∉ E j := by
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp (hk.isClosed.isOpen_compl.mem_nhds hx)
  filter_upwards [hd.eventually (eventually_lt_nhds hr)] with j hj
  intro h
  have hf := hausdorffEDist_ne_top_of_nonempty_of_bounded (hn j) hnk
    (he j).isBounded hk.isBounded
  obtain ⟨y,hy,hyx⟩ := exists_dist_lt_of_hausdorffDist_lt h hj hf
  exact hsub (mem_ball.mpr ((dist_comm y x).trans_lt hyx)) hy

/-- A single ball contains the whole sequence and its limit. -/
theorem bounded_of_hausdorff (hk : IsCompact K) (hnk : K.Nonempty)
    (he : ∀ j, IsCompact (E j)) (hn : ∀ j, (E j).Nonempty)
    (hd : Tendsto (fun j => hausdorffDist (E j) K) atTop (𝓝 0)) :
    ∃ R : ℝ, K ⊆ closedBall 0 R ∧ ∀ j, E j ⊆ closedBall 0 R := by
  obtain ⟨R,hR⟩ := (isBounded_iff_subset_closedBall 0).mp hk.isBounded
  obtain ⟨C,hC⟩ := hd.bddAbove_range
  have hbound (j : ℕ) : hausdorffDist (E j) K ≤ C := hC (mem_range_self j)
  refine ⟨max R ((C+1) + R), hR.trans (closedBall_subset_closedBall (le_max_left _ _)), ?_⟩
  intro j x hx
  have hf := hausdorffEDist_ne_top_of_nonempty_of_bounded (hn j) hnk
    (he j).isBounded hk.isBounded
  have hj : hausdorffDist (E j) K < C + 1 := (hbound j).trans_lt (lt_add_one C)
  obtain ⟨y,hy,hxy⟩ := exists_dist_lt_of_hausdorffDist_lt hx hj hf
  exact mem_closedBall.mpr ((dist_triangle x y 0).trans
    ((add_le_add hxy.le (mem_closedBall.mp (hR hy))).trans (le_max_right _ _)))

variable [InnerProductSpace ℝ V]

/-- A convex set approximating a closed ball within less than its radius
must contain the center. Apply the nearest-point inequality in the direction
from the metric projection back to the missing center. -/
theorem mem_of_ball_approximation (hs : IsComplete S) (hn : S.Nonempty)
    (hc : Convex ℝ S) {r : ℝ} (hr : 0 < r)
    (ha : ∀ z ∈ closedBall x r, ∃ y ∈ S, dist y z < r) : x ∈ S := by
  by_contra hx
  obtain ⟨p,hp,hm⟩ := exists_norm_eq_iInf_of_complete_convex hn hs hc x
  have hne : x - p ≠ 0 := sub_ne_zero.mpr (fun h => hx (h.symm ▸ hp))
  let u := ‖x-p‖⁻¹ • (x - p)
  have hu : ‖u‖ = 1 := by
    unfold u
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)
  have hz : r • u + x ∈ closedBall x r := by
    rw [mem_closedBall,dist_add_self_left,norm_smul,hu,mul_one,Real.norm_eq_abs,abs_of_pos hr]
  obtain ⟨y,hy,hd⟩ := ha _ hz
  have h₁ : 0 ≤ inner ℝ u (x-y) := by
    rw [show x - y = (x-p) - (y-p) by abel, inner_sub_right]
    unfold u
    rw [real_inner_smul_left, real_inner_smul_left,real_inner_self_eq_norm_sq]
    exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left
      (((norm_eq_iInf_iff_real_inner_le_zero hc hp).mp hm y hy).trans (sq_nonneg _))
      (by positivity))
  have h₂ : inner ℝ u (r • u + x - y) < r := by
    apply lt_of_le_of_lt (real_inner_le_norm _ _)
    rwa [hu,one_mul,← dist_eq_norm,dist_comm]
  rw [add_sub_assoc,inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hu] at h₂
  linarith

/-- Hausdorff convergence of nonempty compact convex sets gives eventual
membership at every interior point, without an interior hypothesis on the limit. -/
theorem eventually_mem_of_hausdorff (hk : IsCompact K)
    (he : ∀ j, IsCompact (E j)) (hn : ∀ j, (E j).Nonempty)
    (hc : ∀ j, Convex ℝ (E j))
    (hd : Tendsto (fun j => hausdorffDist (E j) K) atTop (𝓝 0))
    (hx : x ∈ interior K) : ∀ᶠ j in atTop, x ∈ E j := by
  obtain ⟨r,hr,hsub⟩ := nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  filter_upwards [hd.eventually (eventually_lt_nhds hr)] with j hj
  have hf := hausdorffEDist_ne_top_of_nonempty_of_bounded (hn j)
    (show K.Nonempty from ⟨x,interior_subset hx⟩) (he j).isBounded hk.isBounded
  exact mem_of_ball_approximation (he j).isComplete (hn j) (hc j) hr fun z hz =>
    exists_dist_lt_of_hausdorffDist_lt' (hsub hz) hj hf

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
variable (μ : Measure V) [μ.IsAddHaarMeasure]

/-- Almost-everywhere stabilization suffices for the lower semicontinuity
interface, including limits of empty interior. -/
theorem ae_membership_of_hausdorff (hk : IsCompact K) (hnk : K.Nonempty)
    (hck : Convex ℝ K) (he : ∀ j, IsCompact (E j)) (hn : ∀ j, (E j).Nonempty)
    (hc : ∀ j, Convex ℝ (E j))
    (hd : Tendsto (fun j => hausdorffDist (E j) K) atTop (𝓝 0)) :
    ∀ᵐ x ∂μ, ∀ᶠ j in atTop, x ∈ E j ↔ x ∈ K := by
  have hf : ∀ᵐ x ∂μ, x ∉ frontier K := by
    rw [ae_iff]
    simpa using hck.addHaar_frontier μ
  filter_upwards [hf] with x hx
  by_cases h : x ∈ K
  · have hi : x ∈ interior K := by
      by_contra h'
      exact hx ⟨subset_closure h,h'⟩
    filter_upwards [eventually_mem_of_hausdorff hk he hn hc hd hi] with j hj
    exact iff_of_true hj h
  · filter_upwards [eventually_notMem_of_hausdorff hk hnk he hn hd h] with j hj
    exact iff_of_false hj h

/-- Almost-everywhere membership and a common bounded set give convergence
in symmetric difference, even for a degenerate limit. -/
theorem symmDiff_of_hausdorff (hk : IsCompact K) (hnk : K.Nonempty)
    (hck : Convex ℝ K) (he : ∀ j, IsCompact (E j)) (hn : ∀ j, (E j).Nonempty)
    (hc : ∀ j, Convex ℝ (E j))
    (hd : Tendsto (fun j => hausdorffDist (E j) K) atTop (𝓝 0)) :
    Tendsto (fun j => μ (symmDiff (E j) K)) atTop (𝓝 0) := by
  obtain ⟨R,hK,hE⟩ := bounded_of_hausdorff hk hnk he hn hd
  have hA := ae_membership_of_hausdorff μ hk hnk hck he hn hc hd
  let B := closedBall (0 : V) R
  let S (j : ℕ) := symmDiff (E j) K
  have hS (j : ℕ) : MeasurableSet (S j) := (he j).measurableSet.symmDiff hk.measurableSet
  have hm (j : ℕ) : Measurable ((S j).indicator (1 : V → ℝ≥0∞)) :=
    measurable_const.indicator (hS j)
  have hb (j : ℕ) : (S j).indicator (1 : V → ℝ≥0∞) ≤ᵐ[μ] B.indicator 1 := by
    have hsub : S j ⊆ B := symmDiff_subset_union.trans (union_subset (hE j) hK)
    apply Eventually.of_forall
    intro x
    by_cases hx : x ∈ S j
    · rw [indicator_of_mem hx,indicator_of_mem (hsub hx)]
    · rw [indicator_of_notMem hx]
      exact bot_le
  have hf : (∫⁻ x, B.indicator (1 : V → ℝ≥0∞) x ∂μ) ≠ ⊤ := by
    rw [lintegral_indicator_one (show MeasurableSet B from measurableSet_closedBall)]
    exact (isCompact_closedBall _ _).measure_lt_top.ne
  have ha : ∀ᵐ x ∂μ, Tendsto (fun j => (S j).indicator (1 : V → ℝ≥0∞) x)
      atTop (𝓝 0) := by
    filter_upwards [hA] with x hx
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hx] with j hj
    have h : x ∉ S j := by simp [S,mem_symmDiff,hj]
    exact (indicator_of_notMem h _).symm
  have ht := tendsto_lintegral_of_dominated_convergence (f := fun _ => 0)
    (B.indicator 1) hm hb hf ha
  simpa only [lintegral_indicator_one (hS _),lintegral_const,zero_mul] using ht


end LiMath.Analysis
end
