module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Absorb the square-root errors of the moving metric. The measures may
vary: no uniform pointwise bound or domination of the Hessians is used. -/
open Set Filter MeasureTheory
open scoped Topology
noncomputable section

namespace Crossing.Contact

private theorem sqrt_error_pointwise {L j h t : ℝ} (hL : 0 ≤ L) (hj : 0 ≤ j)
    (hh : 0 ≤ h) (ht : 0 < t) :
    4 * Real.sqrt (L * j * h) + 2 * Real.sqrt j ≤ (4 * L + 1) / t * j + t * (h + 1) := by
  have a := sq_nonneg (2 * Real.sqrt (L * j) - t * Real.sqrt h)
  rw [sub_sq, mul_pow, mul_pow, Real.sq_sqrt (mul_nonneg hL hj), Real.sq_sqrt hh] at a
  have b := sq_nonneg (Real.sqrt j - t)
  rw [sub_sq, Real.sq_sqrt hj] at b
  rw [Real.sqrt_mul (mul_nonneg hL hj), div_mul_eq_mul_div, ← sub_le_iff_le_add, le_div_iff₀ ht]
  linarith only [a, b]

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    {μ : Measure Ω} [IsFiniteMeasure μ] {j h : Ω → ℝ} {L t : ℝ}

/-- The L¹ estimate also proves integrability from a.e. strong measurability.
The free parameter multiplies both the Hessian integral and the total mass. -/
theorem integral_sqrt_error_le {f : Ω → E} (hL : 0 ≤ L)
    (hj : Integrable j μ) (hh : Integrable h μ)
    (hj0 : ∀ᵐ x ∂μ, 0 ≤ j x) (hh0 : ∀ᵐ x ∂μ, 0 ≤ h x)
    (hf : AEStronglyMeasurable f μ)
    (he : ∀ᵐ x ∂μ, ‖f x‖ ≤ 4 * Real.sqrt (L * j x * h x) + 2 * Real.sqrt (j x))
    (ht : 0 < t) :
    Integrable f μ ∧ (∫ x, ‖f x‖ ∂μ) ≤
      (4 * L + 1) / t * (∫ x, j x ∂μ) + t * ((∫ x, h x ∂μ) + μ.real univ) := by
  have hm : ∀ᵐ x ∂μ, ‖f x‖ ≤ (4 * L + 1) / t * j x + t * (h x + 1) := by
    filter_upwards [he,hj0,hh0] with x he' hj' hh'
    exact he'.trans (sqrt_error_pointwise hL hj' hh' ht)
  have ha := hj.const_mul ((4 * L + 1) / t)
  have hb : Integrable (fun x => t * (h x + 1)) μ :=
    (hh.add (integrable_const (1 : ℝ))).const_mul t
  have hi : Integrable f μ := (ha.add hb).mono' hf hm
  refine ⟨hi, (integral_mono_ae hi.norm (ha.add hb) hm).trans_eq ?_⟩
  refine (integral_add ha hb).trans ?_
  rw [integral_const_mul, integral_const_mul,
    integral_add hh (integrable_const _), integral_const, smul_eq_mul, mul_one]

omit [IsFiniteMeasure μ] in
private theorem sqrt_error_abs_L {f : Ω → ℝ}
    (hj0 : ∀ᵐ x ∂μ, 0 ≤ j x) (hh0 : ∀ᵐ x ∂μ, 0 ≤ h x)
    (he : ∀ᵐ x ∂μ, |f x| ≤ 4 * Real.sqrt (L * j x * h x) + 2 * Real.sqrt (j x)) :
    ∀ᵐ x ∂μ, ‖f x‖ ≤ 4 * Real.sqrt (|L| * j x * h x) + 2 * Real.sqrt (j x) := by
  filter_upwards [he, hj0, hh0] with x hx hxj hxh
  rw [Real.norm_eq_abs]
  exact hx.trans (add_le_add (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self L) hxj) hxh))
    (by norm_num)) le_rfl)

theorem integral_abs_sqrt_error_le {f : Ω → ℝ}
    (hj : Integrable j μ) (hh : Integrable h μ)
    (hj0 : ∀ᵐ x ∂μ, 0 ≤ j x) (hh0 : ∀ᵐ x ∂μ, 0 ≤ h x)
    (hf : Integrable f μ)
    (he : ∀ᵐ x ∂μ, |f x| ≤ 4 * Real.sqrt (L * j x * h x) + 2 * Real.sqrt (j x))
    (ht : 0 < t) :
    (∫ x, |f x| ∂μ) ≤
      (4 * |L| + 1) / t * (∫ x, j x ∂μ) + t * ((∫ x, h x ∂μ) + μ.real univ) := by
  simpa only [Real.norm_eq_abs] using
    (integral_sqrt_error_le (abs_nonneg L) hj hh hj0 hh0 hf.aestronglyMeasurable
      (sqrt_error_abs_L hj0 hh0 he) ht).2

variable [NormedSpace ℝ E]

/-- A uniform bound on the sum of the mass and the integral of h suffices.
Only eventual bounds are required. A new measure is allowed at every index. -/
theorem tendsto_integral_sqrt_error {ι : Type*} {l : Filter ι}
    {ν : ι → Measure Ω} [∀ i, IsFiniteMeasure (ν i)] {B : ℝ}
    {J H : ι → Ω → ℝ} {F : ι → Ω → E} (hL : 0 ≤ L)
    (hj : ∀ᶠ i in l, Integrable (J i) (ν i))
    (hh : ∀ᶠ i in l, Integrable (H i) (ν i))
    (hj0 : ∀ᶠ i in l, ∀ᵐ x ∂ν i, 0 ≤ J i x)
    (hh0 : ∀ᶠ i in l, ∀ᵐ x ∂ν i, 0 ≤ H i x)
    (hf : ∀ᶠ i in l, AEStronglyMeasurable (F i) (ν i))
    (he : ∀ᶠ i in l, ∀ᵐ x ∂ν i,
      ‖F i x‖ ≤ 4 * Real.sqrt (L * J i x * H i x) + 2 * Real.sqrt (J i x))
    (hb : ∀ᶠ i in l, (∫ x, H i x ∂ν i) + (ν i).real univ ≤ B)
    (h0 : Tendsto (fun i => ∫ x, J i x ∂ν i) l (𝓝 0)) :
    Tendsto (fun i => ∫ x, ‖F i x‖ ∂ν i) l (𝓝 0) ∧
      Tendsto (fun i => ∫ x, F i x ∂ν i) l (𝓝 0) := by
  have htend : Tendsto (fun i => ∫ x, ‖F i x‖ ∂ν i) l (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr ?_
    intro ε hε
    let t := ε / (|B| + 1)
    have ht : 0 < t := by unfold t; positivity
    have hsmall : t * B < ε := calc
      _ < t * (|B| + 1) := mul_lt_mul_of_pos_left (by linarith only [le_abs_self B]) ht
      _ = ε := div_mul_cancel₀ _ (by positivity)
    have hc : Tendsto (fun i => (4 * L + 1) / t * (∫ x, J i x ∂ν i) + t * B)
        l (𝓝 (t * B)) := by
      simpa only [mul_zero, zero_add] using (h0.const_mul ((4 * L + 1) / t)).add_const (t * B)
    filter_upwards [hj, hh, hj0, hh0, hf, he, hb, hc.eventually (gt_mem_nhds hsmall)]
      with i hj' hh' hj0' hh0' hf' he' hb' hε'
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    exact lt_of_le_of_lt ((integral_sqrt_error_le hL hj' hh' hj0' hh0' hf' he' ht).2.trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hb' ht.le))) hε'
  refine ⟨htend, tendsto_iff_norm_sub_tendsto_zero.mpr ?_⟩
  simp only [sub_zero]
  exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    (Eventually.of_forall fun i => norm_integral_le_integral_norm (μ := ν i) (F i)) htend

/-- Directly usable with a quotient J/β in the metric estimate. A positive
lower bound for β is needed only at points where the tested error is nonzero.
There is no measurability or integrability hypothesis on the reciprocal. -/
theorem tendsto_integral_weighted_sqrt_error {ι : Type*} {l : Filter ι}
    {ν : ι → Measure Ω} [∀ i, IsFiniteMeasure (ν i)] {A B : ℝ}
    {J H β : ι → Ω → ℝ} {F : ι → Ω → E} (hL : 0 ≤ L) (hA : 0 < A)
    (hj : ∀ᶠ i in l, Integrable (J i) (ν i))
    (hh : ∀ᶠ i in l, Integrable (H i) (ν i))
    (hj0 : ∀ᶠ i in l, ∀ᵐ x ∂ν i, 0 ≤ J i x)
    (hh0 : ∀ᶠ i in l, ∀ᵐ x ∂ν i, 0 ≤ H i x)
    (hf : ∀ᶠ i in l, AEStronglyMeasurable (F i) (ν i))
    (he : ∀ᶠ i in l, ∀ᵐ x ∂ν i, F i x ≠ 0 → A ≤ β i x ∧
      ‖F i x‖ ≤ 4 * Real.sqrt (L * (J i x / β i x) * H i x) +
        2 * Real.sqrt (J i x / β i x))
    (hb : ∀ᶠ i in l, (∫ x, H i x ∂ν i) + (ν i).real univ ≤ B)
    (h0 : Tendsto (fun i => ∫ x, J i x ∂ν i) l (𝓝 0)) :
    Tendsto (fun i => ∫ x, ‖F i x‖ ∂ν i) l (𝓝 0) ∧
      Tendsto (fun i => ∫ x, F i x ∂ν i) l (𝓝 0) := by
  refine tendsto_integral_sqrt_error (ν := ν) (J := fun i x => A⁻¹ * J i x)
    (H := H) (F := F) hL ?_ hh ?_ hh0 hf ?_ hb ?_
  · exact hj.mono fun i hi => hi.const_mul _
  · exact hj0.mono fun i hi => hi.mono fun x hx => mul_nonneg (inv_nonneg.mpr hA.le) hx
  · filter_upwards [he, hj0, hh0] with i he' hj' hh'
    filter_upwards [he', hj', hh'] with x hx hxj hxh
    by_cases hz : F i x = 0
    · rw [hz, norm_zero]
      positivity
    obtain ⟨hβ, hbound⟩ := hx hz
    have hq : J i x / β i x ≤ A⁻¹ * J i x := by
      rw [div_eq_mul_inv, mul_comm]
      exact mul_le_mul_of_nonneg_right (inv_anti₀ hA hβ) hxj
    exact hbound.trans (add_le_add
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hq hL) hxh)) (by norm_num))
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hq) (by norm_num)))
  · simpa only [integral_const_mul, mul_zero] using h0.const_mul A⁻¹

/-- Scalar sequence on one fixed measure. No positivity hypothesis on L
is necessary since its absolute value gives an upper comparison. -/
theorem tendsto_integral_abs_sqrt_error {J H F : ℕ → Ω → ℝ} {B : ℝ}
    (hj : ∀ i, Integrable (J i) μ) (hh : ∀ i, Integrable (H i) μ)
    (hj0 : ∀ i, ∀ᵐ x ∂μ, 0 ≤ J i x) (hh0 : ∀ i, ∀ᵐ x ∂μ, 0 ≤ H i x)
    (hf : ∀ i, Integrable (F i) μ)
    (he : ∀ i, ∀ᵐ x ∂μ, |F i x| ≤ 4 * Real.sqrt (L * J i x * H i x) + 2 * Real.sqrt (J i x))
    (hb : ∀ i, (∫ x, H i x ∂μ) ≤ B)
    (h0 : Tendsto (fun i => ∫ x, J i x ∂μ) atTop (𝓝 0)) :
    Tendsto (fun i => ∫ x, |F i x| ∂μ) atTop (𝓝 0) ∧
      Tendsto (fun i => ∫ x, F i x ∂μ) atTop (𝓝 0) := by
  simpa only [Real.norm_eq_abs] using
    (tendsto_integral_sqrt_error (ν := fun _ : ℕ => μ) (B := B + μ.real univ)
      (J := J) (H := H) (F := F) (abs_nonneg L) (Eventually.of_forall hj)
      (Eventually.of_forall hh) (Eventually.of_forall hj0) (Eventually.of_forall hh0)
      (Eventually.of_forall fun i => (hf i).aestronglyMeasurable) (Eventually.of_forall fun i =>
        sqrt_error_abs_L (hj0 i) (hh0 i) (he i))
      (Eventually.of_forall fun i => add_le_add (hb i) le_rfl) h0)

end Crossing.Contact
end
