module

public import Frontier.MovingRate

@[expose] public section

/-! The area factor is shared with the volume variation. Only a surface
a.e. limit is used, and the dominating bound is uniform on the fixed body. -/
open Set Filter MeasureTheory Metric LiMath.Analysis
open scoped Topology ContDiff NNReal ENNReal
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K : Set (Model.X n)} {p q u x y : Model.X n} {r t a b : ℝ}

variable {D A B : Set (Model.X n)} {d ψ f : Model.X n → ℝ} {W V : Model.X n → Model.X n}
variable {σ : Measure (Model.X n)} {c : ℝ}
open scoped Pointwise

open MeasureTheory.Measure
variable {F : ℝ → Model.X n → ℝ} {h : ℝ → ℝ} {M : ℝ} {H : Model.X n → ℝ}

theorem moving_surface_limit (hn : 1 ≤ n) (hk : Model.body K)
    (hr : 0 < r) (hs : InnerSpheres K r) (hc : 0 < c)
    (hψ : Continuous ψ)
    (hf : ∀ᶠ t in 𝓝[>] (0:ℝ), Continuous (F t) ∧ ∀ x ∈ K, |F t x| ≤ M)
    (hae : ∀ᵐ x ∂(hausdorffMeasure ((n-1:ℕ):ℝ)).restrict (frontier K),
      Tendsto (fun t => F t x) (𝓝[>] (0:ℝ)) (𝓝 (H x))) :
    let μ := (hausdorffMeasure ((n-1:ℕ):ℝ)).restrict (frontier K)
    Tendsto (fun t => ∫ x in frontier K, ψ x * F t x ∂(Real.toNNReal c • μ))
      (𝓝[>] (0:ℝ)) (𝓝 (c * ∫ x, H x * ψ x ∂μ)) := by
  intro μ
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr
    (rolling_surface_finite hn hk hr hs).ne
  obtain ⟨C,hC⟩ := hk.1.exists_bound_of_continuousOn hψ.continuousOn
  have hlim : Tendsto (fun t => ∫ x, ψ x * F t x ∂μ)
      (𝓝[>] (0:ℝ)) (𝓝 (∫ x, H x * ψ x ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => |C| * M)
      ?_ ?_ (integrable_const _) ?_
    · filter_upwards [hf] with t ht
      exact (hψ.mul ht.1).aestronglyMeasurable
    · filter_upwards [hf] with t ht
      filter_upwards [ae_restrict_mem isClosed_frontier.measurableSet] with x hx
      have hx' := hk.1.isClosed.frontier_subset hx
      rw [norm_mul,Real.norm_eq_abs (F t x)]
      exact mul_le_mul ((hC x hx').trans (le_abs_self C)) (ht.2 x hx') (abs_nonneg _) (abs_nonneg _)
    · filter_upwards [hae] with x hx
      rw [mul_comm (H x)]
      exact hx.const_mul _
  apply (hlim.const_mul c).congr'
  filter_upwards with t
  unfold μ
  rw [Measure.restrict_smul,Measure.restrict_restrict isClosed_frontier.measurableSet,
    inter_self,integral_smul_nnreal_measure,NNReal.smul_def,smul_eq_mul,
    Real.coe_toNNReal _ hc.le]

end Crossing.Contact
end
