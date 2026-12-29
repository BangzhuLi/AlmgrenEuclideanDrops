module

public import Frontier.SmoothGauss

@[expose] public section

open Set Filter MeasureTheory MeasureTheory.Measure
open scoped NNReal ENNReal Topology
noncomputable section
namespace Crossing.Contact
open LiMath.Analysis

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
  {μ : Measure X} [μ.IsAddHaarMeasure] {σ : Measure X} {K : Set X} {N : X → X}

/-- A single smooth test detects both finite surface mass and the bound
by dimension times volume divided by the radius of an inscribed ball.
No prior integrability of the normal or finiteness of the surface measure
is assumed. -/
theorem surface_bound_of_smooth (hk : IsCompact K) (hc : Convex ℝ K)
    (hi : (interior K).Nonempty) (hdim : 1 ≤ Module.finrank ℝ X)
    (ho : ∀ y n, Outer K y n → N y = n) (hG : SmoothGaussLaw K N μ σ)
    {c : X} {r : ℝ} (hr : 0 < r) (hball : Metric.closedBall c r ⊆ K) :
    σ (skin K) < ∞ ∧ r * σ.real (skin K) ≤ (Module.finrank ℝ X : ℝ) * μ.real K := by
  have hS : MeasurableSet (skin K) := by
    rw [skin_eq_frontier hk.isClosed hc hi]
    exact isClosed_frontier.measurableSet
  have hdiv : traceDiv (fun x => x - c) = fun _ => (Module.finrank ℝ X : ℝ) := by
    funext x
    have hd : HasFDerivAt (fun x => x - c) (ContinuousLinearMap.id ℝ X) x :=
      (hasFDerivAt_id (𝕜 := ℝ) x).sub_const c
    rw [traceDiv, hd.fderiv]
    exact LinearMap.trace_id ℝ X
  have hflux : (∫ y in skin K, inner ℝ (N y) (y - c) ∂σ) =
      (Module.finrank ℝ X : ℝ) * μ.real K := by
    rw [← hG (fun x => x - c) (contDiff_id.sub contDiff_const), hdiv,
      setIntegral_const, smul_eq_mul, mul_comm]
  have hp : 0 < (Module.finrank ℝ X : ℝ) * μ.real K := by
    have hdim' : 0 < (Module.finrank ℝ X : ℝ) := Nat.cast_pos.mpr hdim
    exact mul_pos hdim'
      (ENNReal.toReal_pos (measure_pos_of_nonempty_interior μ hi).ne' hk.measure_lt_top.ne)
  have hI : IntegrableOn (fun y => inner ℝ (N y) (y - c)) (skin K) σ := by
    by_contra h
    exact hp.ne ((integral_undef h).symm.trans hflux)
  have hl : ∀ᵐ y ∂σ.restrict (skin K), r ≤ inner ℝ (N y) (y - c) := by
    filter_upwards [ae_restrict_mem hS] with y hy
    obtain ⟨n,hn⟩ := hy
    rw [ho y n hn]
    have hz : c + r • n ∈ K := by
      apply hball
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left,
        norm_smul, Real.norm_eq_abs, abs_of_pos hr, hn.2.1, mul_one]
    have hs := hn.2.2 _ hz
    rw [inner_sub_right, inner_add_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hn.2.1, one_pow, mul_one] at hs
    rw [inner_sub_right]
    linarith
  have hconst : IntegrableOn (fun _ => r) (skin K) σ := by
    refine Integrable.mono hI aestronglyMeasurable_const ?_
    filter_upwards [hl] with y hy
    rw [Real.norm_eq_abs, abs_of_pos hr, Real.norm_eq_abs]
    exact hy.trans (le_abs_self _)
  refine ⟨?_, ?_⟩
  · have hfin := (integrable_const_iff.mp hconst).resolve_left hr.ne'
    simpa only [Measure.restrict_apply_univ] using hfin.measure_univ_lt_top
  · have hm := integral_mono_ae hconst hI hl
    rw [setIntegral_const, smul_eq_mul, mul_comm, hflux] at hm
    exact hm

/-- For a convex body in positive dimension, the smooth divergence law
already forces the supporting surface measure to be finite. -/
theorem surface_finite_of_smooth (hk : IsCompact K) (hc : Convex ℝ K)
    (hi : (interior K).Nonempty) (hdim : 1 ≤ Module.finrank ℝ X)
    (ho : ∀ y n, Outer K y n → N y = n) (hG : SmoothGaussLaw K N μ σ) :
    σ (skin K) < ∞ := by
  obtain ⟨c,hc'⟩ := hi
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hc')
  exact (surface_bound_of_smooth hk hc ⟨c,hc'⟩ hdim ho hG (half_pos hr)
    ((Metric.closedBall_subset_ball (half_lt_self hr)).trans hb)).1

end Crossing.Contact
end
