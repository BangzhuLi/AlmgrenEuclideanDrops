module

public import Frontier.SignedMean

@[expose] public section
open Set Filter Metric
open scoped Topology ContDiff
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K : Set (Model.X n)} {p q u x y : Model.X n} {r t : ℝ}

open MeasureTheory MeasureTheory.Measure
open scoped ENNReal NNReal

private theorem compact_finite_local {Y : Type*} [MetricSpace Y] [MeasurableSpace Y]
    {S : Set Y} (μ : Measure Y) (hs : IsCompact S)
    (h : ∀ p ∈ S, ∃ U ∈ 𝓝 p, μ (S ∩ U) < ⊤) : μ S < ⊤ := by
  classical
  choose! U hU hb using h
  obtain ⟨t,hsub,hcov⟩ := hs.elim_nhds_subcover U hU
  let B (i : ↥t) := S ∩ U i
  have ht : S ⊆ ⋃ i, B i := by
    intro y hy
    obtain ⟨z,hz,he⟩ := mem_iUnion₂.mp (hcov hy)
    exact mem_iUnion.mpr ⟨⟨z,hz⟩,hy,he⟩
  refine (measure_mono ht).trans_lt ((measure_iUnion_le B).trans_lt ?_)
  rw [tsum_fintype]
  exact ENNReal.sum_lt_top.mpr (fun i _ => hb _ (hsub i i.property))

theorem rolling_surface_finite (hn : 1 ≤ n) (hk : Model.body K)
    (hr : 0 < r) (h : InnerSpheres K r) :
    hausdorffMeasure ((n-1 : ℕ) : ℝ) (frontier K) < ⊤ := by
  apply compact_finite_local _ (hk.1.of_isClosed_subset isClosed_frontier
    (frontier_subset_closure.trans hk.1.isClosed.closure_subset))
  intro p hp
  obtain ⟨u,hu⟩ := frontier_outer hk.1.isClosed hk.2.1 hk.2.2 hp
  refine ⟨ball p (r/4),ball_mem_nhds p (by positivity),?_⟩
  have hs : frontier K ∩ ball p (r/4) ⊆ chartSurface K p u '' ball 0 (r/4) := by
    intro y hy
    obtain ⟨hz,he⟩ := chartSurface_inverse hk h hu hr hy.1 hy.2
    exact ⟨_,hz,he⟩
  rw [← tangentSpace_dim hu.2.1]
  have hf := (chartSurface_local hn hk h hu hr).2.1
  refine (measure_mono hs).trans_lt ((hf.hausdorffMeasure_image_le (by positivity)).trans_lt ?_)
  rw [ENNReal.rpow_natCast]
  refine ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.coe_lt_top) ?_
  exact (measure_mono ball_subset_closedBall).trans_lt (isCompact_closedBall _ _).measure_lt_top

end Crossing.Contact
end
