module

public import Frontier.OuterPair
public import Frontier.OuterFlux
public import Frontier.InverseMargin

@[expose] public section

/-! A variational exterior flux bound and the truncated cost give
the first exterior moment without a perimeter measure representation. -/
open Set Filter MeasureTheory Metric LiMath.Analysis
open scoped Topology ENNReal
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K E : Set (Model.X n)} {p : Model.X n} {r R b : ℝ}

theorem exterior_moment_of_flux (hn : 1 ≤ n) (hk : Model.body K)
    (hp : signedSupport K p ≤ -r) (hr : 0 < r)
    (hR : 0 < R) (hsub : ∀ x, signedSupport K x ≤ 1 → ‖x-p‖ ≤ R)
    (he : Bornology.IsBounded E) (u : Model.X n)
    (ht : ∀ V : Model.X n → Model.X n, ContDiff ℝ 1 V →
      (∀ x, ‖V x‖ ≤ (outerHeight K u x)^2) → (∫ y in E, traceDiv V y) ≤ b) :
    (∫ y in E, outerHeight K u y) ≤ 2 / (r/R)^2 * b + ∫ y in E, (outerHeight K u y)^2 := by
  have hfin := (measure_mono (μ := volume) (subset_closure (s := E))).trans_lt
    he.isCompact_closure.measure_lt_top
  have h₂ := outerHeight_sq_integrable hn hk hfin.ne u
  let C := 2 / (r/R)^2
  have hC : 0 ≤ C := by unfold C; positivity
  have h (a : ℝ) (ha : 0 < a) :
      (∫ y in E, outerHeight K u y) ≤
        C * b + (∫ y in E, (outerHeight K u y)^2) + volume.real E * (3*a) := by
    obtain ⟨W,hw,hb',hm'⟩ := exists_outer_flux hn hk hp hr hR hsub ha
    let V := fun y => W (y-u)
    have hv : ContDiff ℝ 1 V := hw.comp (contDiff_id.sub contDiff_const)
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
    have hi : IntegrableOn (traceDiv V) E :=
      ((traceDiv_continuous_C1 hv).continuousOn.integrableOn_compact
        he.isCompact_closure).mono_set subset_closure
    have hi' := hi.const_mul C
    have hcon : IntegrableOn (fun _ : Model.X n => 3*a) E := integrableOn_const hfin.ne
    have hle := integral_mono (outerHeight_integrable hn hk hfin.ne u)
      ((hi'.add h₂).add hcon) hm
    rw [integral_add' (hi'.add h₂) hcon,integral_add' hi' h₂,integral_const_mul,
      setIntegral_const,smul_eq_mul] at hle
    exact hle.trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (ht V hv hb) hC) le_rfl) le_rfl)
  let a : ℕ → ℝ := fun j => 1/((j:ℝ)+1)
  have ha : Tendsto a atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hl := ((ha.const_mul 3).const_mul (volume.real E)).const_add
    (C*b + ∫ y in E, (outerHeight K u y)^2)
  rw [mul_zero,mul_zero,add_zero] at hl
  exact ge_of_tendsto' hl (fun j => h (a j) (by unfold a; positivity))

end Crossing.Contact
end
