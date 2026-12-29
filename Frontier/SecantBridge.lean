module

public import Frontier.TranslationBound
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Comp

@[expose] public section

open Set Filter MeasureTheory MeasureTheory.Measure Metric
open scoped Topology NNReal ENNReal ContDiff
noncomputable section
namespace Crossing.Contact
open Crossing.Alex

variable {n : ℕ} {K E : Set (Model.X n)} {g G : Model.X n → ℝ}
  {t B ε b : ℝ} {π : Measure (Model.X n × Model.X n)}

/-- Fixed positive scale makes the cost continuous even for nonsmooth potentials. -/
def secantCost (g : Model.X n → ℝ) (t : ℝ) (z : Model.X n × Model.X n) : ℝ :=
  (g (z.1 + t • (z.2 - z.1)) - g z.1) / t

theorem continuous_secantCost (hg : Continuous g) (t : ℝ) :
    Continuous (secantCost g t) :=
  ((hg.comp (continuous_fst.add ((continuous_snd.sub continuous_fst).const_smul t))).sub
    (hg.comp continuous_fst)).div_const t

theorem secantCost_tendsto {z : Model.X n × Model.X n} (hd : DifferentiableAt ℝ g z.1) :
    Tendsto (fun t => secantCost g t z) (𝓝[>] (0:ℝ)) (𝓝 (Model.linearCost g z)) := by
  let p := fun t : ℝ => z.1 + t • (z.2 - z.1)
  have hp : p 0 = z.1 := by simp [p]
  have hpd : HasDerivAt p (z.2 - z.1) 0 := by
    simpa only [one_smul, p] using
      ((hasDerivAt_id' (0:ℝ)).smul_const (z.2 - z.1)).const_add z.1
  have hder : HasDerivAt (g ∘ p) (Model.linearCost g z) 0 :=
    hd.hasGradientAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hpd hp.symm
  change Tendsto (fun t : ℝ => (g (p t) - g z.1) / t) _ _
  simpa only [smul_eq_mul, Function.comp_apply, zero_add, hp, div_eq_mul_inv,
    mul_comm] using hder.tendsto_slope_zero_right

private theorem secant_segment {x y : Model.X n} (hx : x ∈ closedBall 0 B)
    (hy : y ∈ closedBall 0 B) (ht : t ∈ Ioc (0:ℝ) 1) :
    x + t • (y - x) ∈ closedBall 0 B := by
  rw [show x + t • (y - x) = (1-t) • x + t • y by module]
  exact convex_closedBall (0 : Model.X n) B hx hy (sub_nonneg.mpr ht.2) ht.1.le (by ring)

private theorem secant_bound {z : Model.X n × Model.X n} {L : ℝ≥0}
    (hl : LipschitzOnWith L g (closedBall 0 B)) (ht : t ∈ Ioc (0:ℝ) 1)
    (hz : z ∈ closedBall 0 B ×ˢ closedBall 0 B) :
    ‖secantCost g t z‖ ≤ (L:ℝ) * (B + B) := by
  have h := lipschitzOnWith_iff_norm_sub_le.mp hl (secant_segment hz.1 hz.2 ht) hz.1
  rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1.le] at h
  have hx : ‖z.1‖ ≤ B := by simpa [Metric.mem_closedBall] using hz.1
  have hy : ‖z.2‖ ≤ B := by simpa [Metric.mem_closedBall] using hz.2
  unfold secantCost
  rw [norm_div, Real.norm_of_nonneg ht.1.le, div_le_iff₀ ht.1]
  refine h.trans ?_
  rw [mul_comm t, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    ((norm_sub_le _ _).trans (add_le_add hy hx)) L.coe_nonneg) ht.1.le

private theorem secant_ball_ae (hK : K ⊆ closedBall 0 B) (hE : E ⊆ closedBall 0 B)
    (hπ : Model.coupling K E π) :
    ∀ᵐ z ∂π, z ∈ closedBall 0 B ×ˢ closedBall 0 B := by
  have hx : ∀ᵐ x ∂π.map Prod.fst, x ∈ closedBall 0 B := by
    rw [hπ.2.1]
    exact ae_mono (Measure.restrict_mono_set volume hK) (ae_restrict_mem measurableSet_closedBall)
  have hy : ∀ᵐ y ∂π.map Prod.snd, y ∈ closedBall 0 B := by
    rw [hπ.2.2]
    exact ae_mono (Measure.restrict_mono_set volume hE) (ae_restrict_mem measurableSet_closedBall)
  filter_upwards [ae_of_ae_map measurable_fst.aemeasurable hx,
    ae_of_ae_map measurable_snd.aemeasurable hy] with z hz h'z
  exact ⟨hz, h'z⟩

theorem coupling_continuous_cost_integrable (hK : K ⊆ closedBall 0 B)
    (hE : E ⊆ closedBall 0 B) (hπ : Model.coupling K E π)
    {c : Model.X n × Model.X n → ℝ} (hc : Continuous c) : Integrable c π := by
  have hD := isCompact_closedBall (0 : Model.X n) B
  obtain ⟨C,hC⟩ := (hD.prod hD).exists_bound_of_continuousOn hc.continuousOn
  let _ : IsFiniteMeasure π := hπ.1
  exact (integrable_const C).mono' hc.aestronglyMeasurable
    ((secant_ball_ae hK hE hπ).mono fun z hz => hC z hz)

/-- The derivative is only required over the first marginal, a.e. with respect
to volume. No gradient convergence under a moving coupling is needed. -/
theorem integral_secantCost_tendsto (hg : ConvexOn ℝ univ g)
    (hK : K ⊆ closedBall 0 B) (hE : E ⊆ closedBall 0 B) (hπ : Model.coupling K E π) :
    Integrable (Model.linearCost g) π ∧
    Tendsto (fun t => ∫ z, secantCost g t z ∂π) (𝓝[>] (0:ℝ))
      (𝓝 (∫ z, Model.linearCost g z ∂π)) := by
  let _ : IsFiniteMeasure π := hπ.1
  have hL : LocallyLipschitzOn (closedBall 0 B) g :=
    (locallyLipschitzOn_univ.mpr hg.locallyLipschitz).mono (subset_univ _)
  obtain ⟨L,hl⟩ := hL.exists_lipschitzOnWith_of_compact (isCompact_closedBall _ _)
  have ht : ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Ioc (0:ℝ) 1 := Ioc_mem_nhdsGT zero_lt_one
  have hlim : ∀ᵐ z ∂π, Tendsto (fun t => secantCost g t z) (𝓝[>] (0:ℝ))
      (𝓝 (Model.linearCost g z)) :=
    (coupling_differentiable_ae hg hπ).mono fun z hz => secantCost_tendsto hz
  have hball := secant_ball_ae hK hE hπ
  constructor
  · have hm : Measurable (Model.linearCost g) :=
      (show Continuous (fun p : Model.X n × Model.X n => inner ℝ p.1 p.2)
        from continuous_fst.inner continuous_snd).measurable.comp
        (((gradient_measurable g).comp measurable_fst).prodMk (measurable_snd.sub measurable_fst))
    apply (integrable_const ((L:ℝ) * (B+B))).mono' hm.aestronglyMeasurable
    filter_upwards [hball, hlim] with z hz hzl
    exact le_of_tendsto hzl.norm (ht.mono fun _ ht' => secant_bound hl ht' hz)
  · refine tendsto_integral_filter_of_norm_le_const (F := secantCost g) ?_ ?_ hlim
    · exact Eventually.of_forall fun t =>
        (continuous_secantCost hg.locallyLipschitz.continuous t).aestronglyMeasurable
    · exact ⟨(L:ℝ) * (B+B), ht.mono fun _ ht' => hball.mono fun _ hz => secant_bound hl ht' hz⟩

theorem secantCost_to_linear (hg : Model.potential g)
    (hK : K ⊆ closedBall 0 B) (hE : E ⊆ closedBall 0 B) (hπ : Model.coupling K E π)
    (hb : ∀ t ∈ Ioc (0:ℝ) 1, b ≤ ∫ z, secantCost g t z ∂π) :
    Integrable (Model.linearCost g) π ∧ b ≤ ∫ z, Model.linearCost g z ∂π := by
  obtain ⟨hi,hl⟩ := integral_secantCost_tendsto hg.1 hK hE hπ
  have ht : ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Ioc (0:ℝ) 1 := Ioc_mem_nhdsGT zero_lt_one
  exact ⟨hi, ge_of_tendsto hl (ht.mono hb)⟩

/-- The supporting plane for G is tested at the interpolated point, so the
error depends only on the values of the two functions on one ball. -/
theorem linearCost_le_secantCost {z : Model.X n × Model.X n}
    (hG : ContDiff ℝ 2 G) (hc : ConvexOn ℝ univ G)
    (hε : ∀ x ∈ closedBall (0 : Model.X n) B, |G x - g x| ≤ ε)
    (ht : t ∈ Ioc (0:ℝ) 1) (hz : z ∈ closedBall 0 B ×ˢ closedBall 0 B) :
    Model.linearCost G z ≤ secantCost g t z + 2 * ε / t := by
  have hs := smooth_gradient_support hG hc z.1 (z.1 + t • (z.2 - z.1))
  rw [add_sub_cancel_left, real_inner_smul_right] at hs
  unfold Model.linearCost secantCost
  rw [← add_div, le_div_iff₀ ht.1, mul_comm _ t]
  linarith only [hs, (abs_le.mp (hε _ hz.1)).1,
    (abs_le.mp (hε _ (secant_segment hz.1 hz.2 ht))).2]

/-- Transfer a linear lower bound for a smooth convex approximation to the
continuous secant cost of g. The mass is unnormalized. -/
theorem integral_linearCost_le_secantCost (hg : Continuous g)
    (hG : ContDiff ℝ 2 G) (hc : ConvexOn ℝ univ G)
    (hε : ∀ x ∈ closedBall (0 : Model.X n) B, |G x - g x| ≤ ε)
    (ht : t ∈ Ioc (0:ℝ) 1) (hK : K ⊆ closedBall 0 B) (hE : E ⊆ closedBall 0 B)
    (hπ : Model.coupling K E π) :
    (∫ z, Model.linearCost G z ∂π) ≤ (∫ z, secantCost g t z ∂π) +
      (2 * ε / t) * (volume E).toReal := by
  let _ : IsFiniteMeasure π := hπ.1
  have hC : Continuous (Model.linearCost G) :=
    ((smooth_gradient_C1 hG).continuous.comp continuous_fst).inner
      (continuous_snd.sub continuous_fst)
  have hi := coupling_continuous_cost_integrable hK hE hπ (continuous_secantCost hg t)
  have hmass : π univ = volume E := by
    simpa [Measure.map_apply measurable_snd MeasurableSet.univ] using
      congrArg (fun μ : Measure (Model.X n) => μ univ) hπ.2.2
  calc
    _ ≤ ∫ z, secantCost g t z + 2 * ε / t ∂π := by
      apply integral_mono_ae (coupling_continuous_cost_integrable hK hE hπ hC)
        (hi.add (integrable_const _))
      filter_upwards [secant_ball_ae hK hE hπ] with z hz
      exact linearCost_le_secantCost hG hc hε ht hz
    _ = _ := by
      rw [integral_add hi (integrable_const _), integral_const, Measure.real, smul_eq_mul,
        hmass, mul_comm _ (2 * ε / t)]

end Crossing.Contact
end
