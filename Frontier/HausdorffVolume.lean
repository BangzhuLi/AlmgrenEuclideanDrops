module

public import Frontier.HausdorffMembership
public import Frontier.SymmDiffLSC

@[expose] public section

open Set Filter MeasureTheory Metric
open scoped Topology ENNReal
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K : Set (Model.X n)} {E : ℕ → Set (Model.X n)}

/-- A single ball contains the whole sequence and its limit. -/
theorem bounded_of_hausdorff (hk : IsCompact K) (hnk : K.Nonempty)
    (he : ∀ j, IsCompact (E j)) (hn : ∀ j, (E j).Nonempty)
    (hd : Tendsto (fun j => hausdorffDist (E j) K) atTop (𝓝 0)) :
    ∃ R : ℝ, K ⊆ closedBall 0 R ∧ ∀ j, E j ⊆ closedBall 0 R :=
  LiMath.Analysis.bounded_of_hausdorff hk hnk he hn hd

/-- Almost-everywhere membership and a common bounded set give convergence
in symmetric difference, even for a degenerate limit. -/
theorem symmDiff_of_hausdorff (hk : IsCompact K) (hnk : K.Nonempty)
    (hck : Convex ℝ K) (he : ∀ j, IsCompact (E j)) (hn : ∀ j, (E j).Nonempty)
    (hc : ∀ j, Convex ℝ (E j))
    (hd : Tendsto (fun j => hausdorffDist (E j) K) atTop (𝓝 0)) :
    Tendsto (fun j => volume (symmDiff (E j) K)) atTop (𝓝 0) :=
  LiMath.Analysis.symmDiff_of_hausdorff volume hk hnk hck he hn hc hd

/-- The two-sided approximation formulation avoids any convention about
the Hausdorff distance to the empty set. -/
theorem hausdorff_of_approximation
    (ha : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
      (∀ x ∈ K, ∃ y ∈ E j, dist x y < ε) ∧ (∀ y ∈ E j, ∃ x ∈ K, dist x y < ε)) :
    Tendsto (fun j => hausdorffDist (E j) K) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [ha (ε / 2) (half_pos hε)] with j hj
  rw [Real.dist_eq,sub_zero,abs_of_nonneg hausdorffDist_nonneg]
  refine lt_of_le_of_lt (hausdorffDist_le_of_mem_dist (half_pos hε).le ?_ ?_) (half_lt_self hε)
  · intro y hy
    obtain ⟨x,hx,hxy⟩ := hj.2 y hy
    exact ⟨x,hx,(dist_comm y x).trans_le hxy.le⟩
  · intro x hx
    obtain ⟨y,hy,hxy⟩ := hj.1 x hx
    exact ⟨y,hy,hxy.le⟩

/-- A fixed positive volume rules out a degenerate limit. Energy lower
semicontinuity uses only measurability of the fixed potential. -/
theorem body_of_approximation (hk : IsCompact K) (hck : Convex ℝ K)
    (he : ∀ j, IsCompact (E j)) (hn : ∀ j, (E j).Nonempty)
    (hc : ∀ j, Convex ℝ (E j)) {v : ℝ} (hv : 0 < v)
    (hvol : ∀ j, volume (E j) = ENNReal.ofReal v)
    (ha : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
      (∀ x ∈ K, ∃ y ∈ E j, dist x y < ε) ∧ (∀ y ∈ E j, ∃ x ∈ K, dist x y < ε)) :
    Model.body K ∧ volume K = ENNReal.ofReal v ∧
    Tendsto (fun j => volume (symmDiff (E j) K)) atTop (𝓝 0) ∧
    ∀ g : Model.X n → ℝ, Measurable g →
      Model.energy g K ≤ liminf (fun j => Model.energy g (E j)) atTop := by
  have hnk : K.Nonempty := by
    obtain ⟨j,hj⟩ := (ha 1 one_pos).exists
    obtain ⟨y,hy⟩ := hn j
    obtain ⟨x,hx,_⟩ := hj.2 y hy
    exact ⟨x,hx⟩
  have hd := symmDiff_of_hausdorff hk hnk hck he hn hc (hausdorff_of_approximation ha)
  have hm : volume K = ENNReal.ofReal v :=
    tendsto_nhds_unique (volume_tendsto_of_symmDiff hd)
      (tendsto_const_nhds.congr' (Eventually.of_forall fun j => (hvol j).symm))
  have hi : (interior K).Nonempty := by
    by_contra hi
    have hsub : K ⊆ frontier K := fun x hx => ⟨subset_closure hx, fun h => hi ⟨x,h⟩⟩
    exact (ENNReal.ofReal_pos.mpr hv).ne' (hm.symm.trans
      (measure_mono_null hsub (hck.addHaar_frontier volume)))
  exact ⟨⟨hk,hck,hi⟩,hm,hd,fun _ hg => energy_le_liminf_of_symmDiff hk.measurableSet
    (fun j => (he j).measurableSet) hd hk.measure_lt_top.ne hg⟩

end Crossing.Contact
end
