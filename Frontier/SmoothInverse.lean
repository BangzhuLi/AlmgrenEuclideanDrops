module

public import Frontier.MollSequence

@[expose] public section

/-! Simultaneous approximation of a global vector-valued Lipschitz map at
all its differentiability points, with no extension or loss in the norm. -/
open Set Filter MeasureTheory
open scoped Topology NNReal
noncomputable section
namespace Crossing.Contact

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {T : X → X} {L : ℝ≥0} {Y : ℕ → X → X}

/-- One sequence, chosen before specifying any point or measure. -/
structure LipSmoothing (T : X → X) (L : ℝ≥0) (Y : ℕ → X → X) : Prop where
  smooth : ∀ j, ContDiff ℝ 2 (Y j)
  lip : ∀ j, LipschitzWith L (Y j)
  deriv_bound : ∀ j x, ‖fderiv ℝ (Y j) x‖ ≤ (L : ℝ)
  error : ∀ j x, dist (Y j x) (T x) ≤ (L : ℝ) / ((j : ℝ) + 1)
  uniform : TendstoUniformly Y T atTop
  deriv : ∀ x, DifferentiableAt ℝ T x →
    Tendsto (fun j => fderiv ℝ (Y j) x) atTop (𝓝 (fderiv ℝ T x))

theorem LipSmoothing.pointwise (h : LipSmoothing T L Y) (x : X) :
    Tendsto (fun j => Y j x) atTop (𝓝 (T x)) :=
  h.uniform.tendsto_at x

theorem LipSmoothing.C1 (h : LipSmoothing T L Y) (j : ℕ) : ContDiff ℝ 1 (Y j) :=
  (h.smooth j).of_le (by norm_num)

theorem exists_lip_smoothing [FiniteDimensional ℝ X] (hT : LipschitzWith L T) :
    ∃ Y, LipSmoothing T L Y := by
  borelize X
  let μ : Measure X := Measure.addHaar
  obtain ⟨k,hk,hs,hpos,hm⟩ := exists_unit_kernel μ
  let r : ℕ → ℝ := fun j => 1 / ((j : ℝ) + 1)
  have hr (j : ℕ) : 0 < r j := by unfold r; positivity
  have ht : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have ht' : Tendsto r atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨ht, Eventually.of_forall hr⟩
  have hsm j := moll_smooth hT hk hs hpos hm (hr j)
  refine ⟨fun j => moll μ k T (r j), fun j => (hsm j).1, fun j => (hsm j).2.1,
    fun j _ => norm_fderiv_le_of_lipschitz ℝ (hsm j).2.1, ?_, ?_, ?_⟩
  · intro j x
    simpa only [r, ← mul_div_assoc, mul_one] using (hsm j).2.2 x
  · rw [Metric.tendstoUniformly_iff]
    intro ε hε
    have hz : Tendsto (fun j => (L : ℝ) * r j) atTop (𝓝 0) := by
      simpa only [mul_zero] using ht.const_mul (L : ℝ)
    filter_upwards [hz.eventually (gt_mem_nhds hε)] with j hj
    intro x
    rw [dist_comm]
    exact lt_of_le_of_lt ((hsm j).2.2 x) hj
  · intro x hd
    exact (moll_fderiv_tendsto hT hd hk hs hpos hm).comp ht'

end Crossing.Contact
end
