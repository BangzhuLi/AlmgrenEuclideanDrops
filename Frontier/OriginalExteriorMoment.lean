import Frontier.OuterPair
import Frontier.OuterFlux
import Frontier.FiniteDiv
import Frontier.PerimeterMeasure

/-! First exterior moment on an arbitrary competitor of finite volume
and perimeter. The coefficient is determined only by the source. -/
open Set Filter MeasureTheory Metric LiMath.Analysis
open scoped Topology ENNReal
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K E : Set (Model.X n)} {p : Model.X n} {r R : ℝ}

theorem original_exterior_moment (hn : 1 ≤ n) (hk : Model.body K)
    (hp : signedSupport K p ≤ -r) (hr : 0 < r)
    (hR : 0 < R) (hsub : ∀ x, signedSupport K x ≤ 1 → ‖x-p‖ ≤ R)
    (he : Model.finitePerimeter E) (hv : volume E ≠ ⊤) (u : Model.X n)
    {μ : Measure (Model.X n)} (hμ : IsPerimeterMeasure E μ) :
    (∫ y in E, outerHeight K u y) ≤ 2 / (r/R)^2 * (∫ y, (outerHeight K u y)^2 ∂μ) +
      ∫ y in E, (outerHeight K u y)^2 := by
  obtain ⟨σ,hσ⟩ := exists_fluxBoundary hn he hv
  let b := ∫ y, (outerHeight K u y)^2 ∂μ
  have h₂ := outerHeight_sq_integrable hn hk hv u
  let C := 2 / (r/R)^2
  have hc : 0 < C := by unfold C; positivity
  have hC := hc.le
  have ho (y) : outerHeight K u y ∈ Icc (0:ℝ) 1 :=
    ⟨le_min zero_le_one (le_max_left _ _),min_le_left _ _⟩
  have ho' (y) : outerHeight K u y ^ 2 ≤ 1 :=
    (pow_le_pow_left₀ (ho y).1 (ho y).2 2).trans_eq (one_pow _)
  have hm' : Continuous (fun y => (outerHeight K u y)^2) :=
    (continuous_const.min (continuous_const.max
      ((continuous_signedSupport hn hk).comp (continuous_id.sub continuous_const)))).pow 2
  have ht (V : Model.X n → Model.X n) (hV : ContDiff ℝ 1 V)
      (hb : ∀ y, ‖V y‖ ≤ (outerHeight K u y)^2) (hi : IntegrableOn (traceDiv V) E) :
      (∫ y in E, traceDiv V y) ≤ b := by
    have hI := hσ.pairing (V := V) (k := fun y => -(outerHeight K u y ^ 2))
      (C := 0) he hV hi (fun y => (hb y).trans (ho' y)) hm'.neg.measurable
      (fun y => by rw [abs_neg,abs_of_nonneg (sq_nonneg _)];exact ho' y)
      (by
        intro y ν hν
        have hle : inner ℝ ν (V y) ≤ outerHeight K u y ^ 2 :=
          (real_inner_le_norm ν (V y)).trans (by rw [hν,one_mul];exact hb y)
        linarith only [hle])
    rw [integral_neg,zero_mul] at hI
    unfold b
    rw [hμ.unique (hσ.first he) he,integral_map measurable_fst.aemeasurable hm'.aestronglyMeasurable]
    linarith only [hI]
  have h (a : ℝ) (ha : 0 < a) :
      (∫ y in E, outerHeight K u y) ≤
        C * b + (∫ y in E, (outerHeight K u y)^2) + volume.real E * (3*a) := by
    obtain ⟨W,hw,hb',hm'⟩ := exists_outer_flux hn hk hp hr hR hsub ha
    let V := fun y => W (y-u)
    have hsV : ContDiff ℝ 1 V := hw.comp (contDiff_id.sub contDiff_const)
    have hb (y) : ‖V y‖ ≤ (outerHeight K u y)^2 := by
      simpa [V,outerHeight] using hb' (y-u)
    have hdiv (y) : traceDiv V y = traceDiv W (y-u) := by
      have hd := ((hw.differentiable one_ne_zero (y-u)).hasFDerivAt.comp y
        ((hasFDerivAt_id (𝕜 := ℝ) y).sub_const u))
      rw [ContinuousLinearMap.comp_id] at hd
      change HasFDerivAt V _ y at hd
      rw [traceDiv,hd.fderiv,traceDiv]
    have hm (y) : outerHeight K u y ≤ C * traceDiv V y + (outerHeight K u y)^2 + 3*a := by
      rw [hdiv]
      simpa [C,outerHeight] using hm' (y-u)
    have hi : IntegrableOn (traceDiv V) E := by
      refine integrable_div_of_lower_bound hn he hv hsV (fun y => (hb y).trans (ho' y))
        (show 0 ≤ (1+3*a)/C by positivity) (fun y => ?_)
      rw [← neg_div,div_le_iff₀ hc]
      linarith only [hm y,(ho y).1,ho' y]
    have hi' := hi.const_mul C
    have hcon : IntegrableOn (fun _ : Model.X n => 3*a) E := integrableOn_const hv
    have hle := integral_mono (outerHeight_integrable hn hk hv u)
      ((hi'.add h₂).add hcon) hm
    rw [integral_add' (hi'.add h₂) hcon,integral_add' hi' h₂,integral_const_mul,
      setIntegral_const,smul_eq_mul] at hle
    exact hle.trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (ht V hsV hb hi) hC) le_rfl) le_rfl)
  let a : ℕ → ℝ := fun j => 1/((j:ℝ)+1)
  have ha : Tendsto a atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hl := ((ha.const_mul 3).const_mul (volume.real E)).const_add
    (C*b + ∫ y in E, (outerHeight K u y)^2)
  rw [mul_zero,mul_zero,add_zero] at hl
  exact ge_of_tendsto' hl (fun j => h (a j) (by unfold a; positivity))

end Crossing.Contact
end
