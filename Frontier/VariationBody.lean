module

public import Frontier.ConcaveVariation
public import Frontier.HausdorffMembership
public import LiMath.Geometry.CompactHull

@[expose] public section

/-! R40 section 2. The displaced boundary and its convex hull are controlled
for both signs of time. A fixed interior ball persists for small times.
The velocity is only assumed continuous on the original boundary. -/
open Set Filter Metric
open scoped Topology Pointwise

noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K : Set (Model.X n)} {r : ℝ} {φ : Model.X n → ℝ}

private theorem variation_frontier_compact (hk : Model.body K) : IsCompact (frontier K) :=
  hk.1.of_isClosed_subset isClosed_frontier hk.1.isClosed.frontier_subset

private theorem variation_frontier_nonempty (hn : 1 ≤ n) (hk : Model.body K) :
    (frontier K).Nonempty := by
  obtain ⟨u, hu⟩ := signedSupport_max hn hk 0
  exact ⟨_, outer_on_frontier (signedMax_outer hk hu)⟩

/-- Recover the full body, including its interior, by taking the convex
hull of the boundary. A nonzero separating direction attains its maximum
on the boundary, so the nearest-point inequality excludes a missing point. -/
theorem body_convexHull_frontier (hn : 1 ≤ n) (hk : Model.body K) :
    convexHull ℝ (frontier K) = K := by
  refine Set.Subset.antisymm (convexHull_min hk.1.isClosed.frontier_subset hk.2.1) ?_
  intro x hx
  by_contra hx'
  have hc := convex_convexHull ℝ (frontier K)
  have hcl := LiMath.Geometry.compact_hull (variation_frontier_compact hk)
  obtain ⟨y, hy, hm⟩ := exists_norm_eq_iInf_of_complete_convex
    (variation_frontier_nonempty hn hk).convexHull hcl.isComplete hc x
  have hxy : x - y ≠ 0 := sub_ne_zero.mpr (fun he => hx' (he.symm ▸ hy))
  let u := ‖x-y‖⁻¹ • (x-y)
  have hu : ‖u‖ = 1 := by
    unfold u
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos
      (inv_pos.mpr (norm_pos_iff.mpr hxy)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hxy)]
  obtain ⟨p, hp, _, hpmax⟩ := bodySupport_max hk u
  have hout : Outer K p u := by
    refine ⟨hp, hu, fun z hz => ?_⟩
    rw [inner_sub_right]
    exact sub_nonpos.mpr (hpmax z hz)
  have hp' := subset_convexHull ℝ (frontier K) (outer_on_frontier hout)
  have hab := (norm_eq_iInf_iff_real_inner_le_zero hc hy).mp hm p hp'
  have hub : inner ℝ u (p-y) ≤ 0 := by
    unfold u
    rw [real_inner_smul_left]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hab
  rw [inner_sub_right] at hub
  have hpos : 0 < inner ℝ u (x-y) := by
    unfold u
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
    exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr hxy)) (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hxy))
  rw [inner_sub_right] at hpos
  linarith only [hpos, hub, hpmax x hx]

/-- One-sided approximation survives taking convex hulls. -/
theorem convexHull_approximation {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {S T : Set X} {a : ℝ}
    (h : ∀ x ∈ S, ∃ y ∈ T, dist x y ≤ a) :
    ∀ x ∈ convexHull ℝ S, ∃ y ∈ convexHull ℝ T, dist x y ≤ a := by
  have hsub : S ⊆ convexHull ℝ T + closedBall 0 a := by
    intro x hx
    obtain ⟨y, hy, hd⟩ := h x hx
    exact Set.mem_add.mpr ⟨y, subset_convexHull ℝ T hy, x-y,
      by simpa only [mem_closedBall, dist_zero_right, ← dist_eq_norm] using hd,
      by abel⟩
  have hcv := (convex_convexHull ℝ T).add (convex_closedBall (0 : X) a)
  intro x hx
  obtain ⟨y, hy, w, hw, rfl⟩ := Set.mem_add.mp (convexHull_min hsub hcv hx)
  refine ⟨y, hy, ?_⟩
  simpa only [dist_eq_norm, add_sub_cancel_left, mem_closedBall, sub_zero] using hw

theorem normalVariation_zero (hn : 1 ≤ n) (hk : Model.body K) (φ : Model.X n → ℝ) :
    normalVariation K φ 0 = K := by
  simpa [normalVariation] using body_convexHull_frontier hn hk

theorem normalVariation_compact_convex (hn : 1 ≤ n) (hk : Model.body K)
    (hr : 0 < r) (h : InnerSpheres K r) (hφ : ContinuousOn φ (frontier K)) (t : ℝ) :
    IsCompact (normalVariation K φ t) ∧ Convex ℝ (normalVariation K φ t) ∧
    (normalVariation K φ t).Nonempty := by
  have hN : ContinuousOn (gradient (signedSupport K)) (frontier K) := by
    apply LipschitzOnWith.continuousOn (K := Real.toNNReal (2/r))
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (by positivity : 0 ≤ 2/r)]
    exact (signed_collar hn hk hr h).2.2 _ (by rw [Set.mem_ofPred_eq, signedSupport_frontier hn hk hx]; linarith)
      _ (by rw [Set.mem_ofPred_eq, signedSupport_frontier hn hk hy]; linarith)
  unfold normalVariation
  refine ⟨LiMath.Geometry.compact_hull ?_, convex_convexHull ℝ _,
    ((variation_frontier_nonempty hn hk).image _).convexHull⟩
  exact (variation_frontier_compact hk).image_of_continuousOn
    (continuousOn_id.add ((continuousOn_const.mul hφ).smul hN))

/-- Every point at one time has a point at the other time with the
same displacement bound as on the generating boundary. -/
theorem normalVariation_approximation (hn : 1 ≤ n) (hk : Model.body K)
    (hr : 0 < r) (h : InnerSpheres K r) {M : ℝ} (hb : ∀ x ∈ frontier K, ‖φ x‖ ≤ M)
    (s t : ℝ) :
    ∀ y ∈ normalVariation K φ s, ∃ z ∈ normalVariation K φ t, dist y z ≤ |s-t| * M := by
  apply convexHull_approximation
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨_, ⟨x, hx, rfl⟩, ?_⟩
  have hc : -(r/2) < signedSupport K x := by rw [signedSupport_frontier hn hk hx]; linarith
  have hu := ((signed_collar hn hk hr h).2.1 x hc).1
  rw [dist_eq_norm, add_sub_add_left_eq_sub, ← sub_smul, ← sub_mul,
    norm_smul, hu, mul_one, norm_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hb x hx) (abs_nonneg _)

/-- Two-sided Hausdorff control, uniform over all times. -/
theorem normalVariation_hausdorff_le (hn : 1 ≤ n) (hk : Model.body K)
    (hr : 0 < r) (h : InnerSpheres K r) {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ x ∈ frontier K, ‖φ x‖ ≤ M) (s t : ℝ) :
    hausdorffDist (normalVariation K φ s) (normalVariation K φ t) ≤ |s-t| * M := by
  refine hausdorffDist_le_of_mem_dist (by positivity)
    (normalVariation_approximation hn hk hr h hb s t) ?_
  rw [abs_sub_comm]
  exact normalVariation_approximation hn hk hr h hb t s

theorem normalVariation_tendsto (hn : 1 ≤ n) (hk : Model.body K)
    (hr : 0 < r) (h : InnerSpheres K r) (hφ : ContinuousOn φ (frontier K)) :
    Tendsto (fun t => hausdorffDist (normalVariation K φ t) K) (𝓝 0) (𝓝 0) := by
  obtain ⟨M,hb⟩ := (variation_frontier_compact hk).exists_bound_of_continuousOn hφ
  obtain ⟨x,hx⟩ := variation_frontier_nonempty hn hk
  have hM := (norm_nonneg _).trans (hb x hx)
  have ht : Tendsto (fun t : ℝ => |t| * M) (𝓝 0) (𝓝 0) := by
    simpa using (show Continuous (fun t : ℝ => |t| * M) by fun_prop).tendsto 0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => hausdorffDist_nonneg) ?_
  intro t
  simpa only [normalVariation_zero hn hk, sub_zero] using
    normalVariation_hausdorff_le hn hk hr h hM hb t 0

/-- A prescribed closed ball of twice the desired radius suffices.
The centre is unchanged for positive and negative small times. -/
theorem normalVariation_inball (hn : 1 ≤ n) (hk : Model.body K)
    (hr : 0 < r) (h : InnerSpheres K r) (hφ : ContinuousOn φ (frontier K))
    {c : Model.X n} {a : ℝ} (ha : 0 < a) (hball : closedBall c (2*a) ⊆ K) :
    ∀ᶠ t in 𝓝 (0 : ℝ), closedBall c a ⊆ normalVariation K φ t := by
  obtain ⟨M,hb⟩ := (variation_frontier_compact hk).exists_bound_of_continuousOn hφ
  have he : ∀ᶠ t in 𝓝 (0 : ℝ), |0-t| * M < a :=
    (show Continuous (fun t : ℝ => |0-t| * M) by fun_prop).continuousAt.eventually
      (gt_mem_nhds (by simpa using ha))
  filter_upwards [he] with t ht
  obtain ⟨hc, hcv, hne⟩ := normalVariation_compact_convex hn hk hr h hφ t
  intro x hx
  apply mem_of_ball_approximation hc.isComplete hne hcv ha
  intro z hz
  have hz' : z ∈ K := by
    apply hball
    exact closedBall_subset_closedBall' (by rw [mem_closedBall] at hx; linarith : a + dist x c ≤ 2*a) hz
  have hz₀ : z ∈ normalVariation K φ 0 := by rw [normalVariation_zero hn hk]; exact hz'
  obtain ⟨y, hy, hyz⟩ := normalVariation_approximation hn hk hr h hb 0 t z hz₀
  exact ⟨y, hy, (dist_comm y z).trans_lt (hyz.trans_lt ht)⟩

theorem normalVariation_eventually_body (hn : 1 ≤ n) (hk : Model.body K)
    (hr : 0 < r) (h : InnerSpheres K r) (hφ : ContinuousOn φ (frontier K)) :
    ∀ᶠ t in 𝓝 (0 : ℝ), Model.body (normalVariation K φ t) := by
  obtain ⟨u,hu⟩ := signedSupport_max hn hk 0
  have hball := h _ _ (signedMax_outer hk hu)
  have hb := normalVariation_inball hn hk hr h hφ (c := 0 - signedSupport K 0 • u - r • u)
    (half_pos hr) (by rw [two_mul, add_halves]; exact hball)
  filter_upwards [hb] with t ht
  obtain ⟨hc, hcv, _⟩ := normalVariation_compact_convex hn hk hr h hφ t
  exact ⟨hc, hcv, _, mem_interior_iff_mem_nhds.mpr
    (Filter.mem_of_superset (closedBall_mem_nhds _ (half_pos hr)) ht)⟩

end Crossing.Contact
end
