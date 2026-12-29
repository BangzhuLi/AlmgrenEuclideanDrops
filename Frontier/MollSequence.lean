module

public import Frontier.VectorSmooth
public import Frontier.MollRemainder
public import Mathlib.Analysis.Calculus.Rademacher

@[expose] public section

open Set Filter MeasureTheory
open scoped Topology NNReal

namespace Crossing.Contact

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
  {μ : Measure X} [μ.IsAddHaarMeasure]

/-- Derivatives of the mollified field converge at every differentiability point
of the original Lipschitz field, through all positive scales tending to zero. -/
theorem moll_fderiv_tendsto {F : X → X} {L : ℝ≥0} {p : X → ℝ} {x : X}
    (hF : LipschitzWith L F) (hd : DifferentiableAt ℝ F x)
    (hp : ContDiff ℝ 2 p) (hs : Function.support p ⊆ Metric.ball 0 1)
    (hpos : ∀ z, 0 ≤ p z) (hm : ∫ z, p z ∂μ = 1) :
    Tendsto (fun r : ℝ => fderiv ℝ (moll μ p F r) x) (𝓝[>] 0) (𝓝 (fderiv ℝ F x)) := by
  refine (moll_remainder hF.continuous hd hp hs hm).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  change 0 < r at hr
  have hsm := (moll_smooth hF hp hs hpos hm hr).1
  have ha : HasFDerivAt (fun y : X => x + r • y)
      (r • ContinuousLinearMap.id ℝ X) 0 :=
    ((hasFDerivAt_id (𝕜 := ℝ) (0 : X)).const_smul r).const_add x
  have hg := (hsm.differentiable (by norm_num) (x + r • (0 : X))).hasFDerivAt
  have heq : moll μ p F r ∘ (fun y : X => x + r • y) =
      (fun y : X => ∫ z, p (y - z) • F (x + r • z) ∂μ) :=
    funext (moll_rescale F p r x)
  rw [← heq, (hg.comp 0 ha).fderiv, ContinuousLinearMap.comp_smul,
    ContinuousLinearMap.comp_id, inv_smul_smul₀ hr.ne', smul_zero, add_zero]

/-- On any measurable set with null frontier, a Lipschitz field admits smooth
approximants with one common global Lipschitz bound, uniform convergence on
the set, and almost-everywhere convergence of the ambient derivatives there.
The extension may increase the Lipschitz constant by a dimensional factor. -/
theorem smooth_lip_sequence {K : Set X} {ξ : X → X} {L : ℝ≥0}
    (hk : MeasurableSet K) (hb : μ (frontier K) = 0) (hl : LipschitzOnWith L ξ K) :
    ∃ (Y : ℕ → X → X) (e : ℕ → ℝ) (B : ℝ≥0),
      Tendsto e atTop (𝓝 0) ∧ (∀ n, ContDiff ℝ 2 (Y n)) ∧
      (∀ n, LipschitzWith B (Y n)) ∧
      (∀ n x, x ∈ K → dist (Y n x) (ξ x) ≤ e n) ∧
      (∀ᵐ x ∂μ.restrict K,
        Tendsto (fun n => fderiv ℝ (Y n) x) atTop (𝓝 (fderiv ℝ ξ x))) := by
  obtain ⟨F, hF, heq⟩ := hl.extend_finite_dimension
  obtain ⟨p, hp, hs, hpos, hm⟩ := exists_unit_kernel μ
  let B := lipschitzExtensionConstant X * L
  let r : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hr (n : ℕ) : 0 < r n := by unfold r; positivity
  have ht : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have ht' : Tendsto r atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨ht, Eventually.of_forall hr⟩
  have smooth (n : ℕ) := moll_smooth hF hp hs hpos hm (hr n)
  refine ⟨fun n => moll μ p F (r n), fun n => (B : ℝ) * r n, B, ?_,
    fun n => (smooth n).1, fun n => (smooth n).2.1, ?_, ?_⟩
  · simpa only [mul_zero] using ht.const_mul (B : ℝ)
  · intro n x hx
    rw [heq hx]
    exact (smooth n).2.2 x
  · have hnull : ∀ᵐ x ∂μ, x ∉ frontier K := by
      simpa only [ae_iff, not_not, Set.ofPred_mem_eq] using hb
    filter_upwards [ae_restrict_mem hk, ae_restrict_of_ae hnull,
      ae_restrict_of_ae (hF.ae_differentiableAt (μ := μ))] with x hx hn hd
    have hi : x ∈ interior K := by
      by_contra h
      exact hn ⟨subset_closure hx, h⟩
    have hnhood := heq.eventuallyEq_of_mem (mem_interior_iff_mem_nhds.mp hi)
    rw [hnhood.fderiv_eq (𝕜 := ℝ)]
    exact (moll_fderiv_tendsto hF hd hp hs hpos hm).comp ht'

end Crossing.Contact
