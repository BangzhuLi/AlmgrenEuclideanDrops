import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Tilt of a unit vector field around a unit vector in a real Hilbert space.
No positivity or measurability of the averaging set is needed. -/
open Set MeasureTheory Filter
open scoped Topology ENNReal
noncomputable section
namespace LiMath.Measure

variable {X Y : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {N : X → Y} {v : Y}

/-- The second moment is exactly twice the deficit of the mean in direction v,
multiplied by the mass. This also holds on a set of zero mass. -/
theorem unit_tilt_second_moment (hi : Integrable N μ) (hu : ∀ᵐ y ∂μ, ‖N y‖ = 1)
    (hv : ‖v‖ = 1) (S : Set X) :
    IntegrableOn (fun y => ‖N y - v‖ ^ 2) S μ ∧
    (∫ y in S, ‖N y - v‖ ^ 2 ∂μ) = 2 * (1 - inner ℝ v (⨍ y in S, N y ∂μ)) * μ.real S := by
  let L : Y →L[ℝ] ℝ := innerSL ℝ v
  have hl : Integrable (fun y => L (N y)) μ := L.integrable_comp hi
  have hd : Integrable (fun y => 2 * (1 - L (N y))) μ :=
    ((integrable_const (1:ℝ)).sub hl).const_mul 2
  have hq : (fun y => 2 * (1 - L (N y))) =ᵐ[μ] fun y => ‖N y - v‖ ^ 2 := by
    filter_upwards [hu] with y hy
    change 2 * (1 - inner ℝ v (N y)) = _
    rw [norm_sub_sq_real,hy,hv,real_inner_comm v (N y)]
    ring
  refine ⟨(hd.congr hq).integrableOn,?_⟩
  rw [← integral_congr_ae (ae_restrict_of_ae (s := S) hq),integral_const_mul,
    integral_sub (integrable_const _) hl.integrableOn,setIntegral_const,
    L.integral_comp_comm hi.integrableOn,← measure_smul_setAverage N (measure_ne_top μ S),
    map_smul,smul_eq_mul,smul_eq_mul]
  change 2 * (μ.real S * 1 - μ.real S * inner ℝ v _) = _
  ring

/-- A small deficit implies a small first moment, by Young's inequality. -/
theorem unit_tilt_integral_le (hi : Integrable N μ) (hu : ∀ᵐ y ∂μ, ‖N y‖ = 1)
    (hv : ‖v‖ = 1) {S : Set X} {ε : ℝ} (hε : 0 < ε)
    (h : 2 * (1 - inner ℝ v (⨍ y in S, N y ∂μ)) ≤ ε ^ 2) :
    (∫ y in S, ‖N y - v‖ ∂μ) ≤ ε * μ.real S := by
  obtain ⟨hs,he⟩ := unit_tilt_second_moment hi hu hv S
  have hf : Integrable (fun y => ‖N y - v‖) μ := (hi.sub (integrable_const v)).norm
  have hb : (∫ y in S, 2 * ε * ‖N y - v‖ ∂μ) ≤
      ∫ y in S, ‖N y - v‖ ^ 2 + ε ^ 2 ∂μ := by
    apply integral_mono_ae (hf.integrableOn.const_mul _) (hs.add (integrable_const _))
    filter_upwards with y
    change 2 * ε * ‖N y - v‖ ≤ ‖N y - v‖ ^ 2 + ε ^ 2
    nlinarith only [sq_nonneg (‖N y - v‖ - ε)]
  rw [integral_const_mul,integral_add hs (integrable_const _),he,setIntegral_const,
    smul_eq_mul] at hb
  apply le_of_mul_le_mul_left _ (mul_pos (by norm_num : (0:ℝ) < 2) hε)
  linarith only [hb,mul_le_mul_of_nonneg_right h (measureReal_nonneg (μ := μ) (s := S))]

/-- If averages of unit vectors converge to a unit vector, the L¹ tilt is
eventually bounded by any prescribed positive multiple of the mass. -/
theorem unit_tilt_eventually_le {ι : Type*} {l : Filter ι} {S : ι → Set X}
    (hi : Integrable N μ) (hu : ∀ᵐ y ∂μ, ‖N y‖ = 1) (hv : ‖v‖ = 1)
    (hl : Tendsto (fun i => ⨍ y in S i, N y ∂μ) l (𝓝 v)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, (∫ y in S i, ‖N y - v‖ ∂μ) ≤ ε * μ.real (S i) := by
  have ht : Tendsto (fun i => 2 * (1 - inner ℝ v (⨍ y in S i, N y ∂μ))) l (𝓝 0) := by
    have hd := ((tendsto_const_nhds (x := (1:ℝ))).sub
      ((tendsto_const_nhds (x := v)).inner (𝕜 := ℝ) hl)).const_mul 2
    rwa [real_inner_self_eq_norm_sq,hv,one_pow,sub_self,mul_zero] at hd
  filter_upwards [ht.eventually (gt_mem_nhds (pow_pos hε 2))] with i hi'
  exact unit_tilt_integral_le hi hu hv hε (le_of_lt hi')

end LiMath.Measure
end
