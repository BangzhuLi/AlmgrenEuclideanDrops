module

public import Frontier.CalibrationTransfer
public import Frontier.UnitMoll
public import Frontier.ScaledMollTrace
public import Frontier.PerimeterRate

@[expose] public section

/-! First variation of the variational perimeter of the actual hull.
The same area coefficient works for every continuous concave speed,
with no centering requirement. -/
open Set Filter MeasureTheory Metric LiMath.Analysis
open scoped Topology ContDiff NNReal ENNReal
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K : Set (Model.X n)} {p q u x y : Model.X n} {r t a b : ℝ}

variable {D A B : Set (Model.X n)} {d ψ f : Model.X n → ℝ} {W V : Model.X n → Model.X n}
variable {σ : Measure (Model.X n)} {c : ℝ}
open scoped Pointwise

open MeasureTheory.Measure

theorem trace_locallyLipschitz_of_two (hV : ContDiff ℝ 2 V) :
    LocallyLipschitz (traceDiv V) := by
  let X := Model.X n
  let T : (X →L[ℝ] X) →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    ((LinearMap.trace ℝ X).comp LinearMap.toContinuousLinearMap.symm.toLinearMap)
  have hd : ContDiff ℝ 1 (fderiv ℝ V) := hV.fderiv_right le_rfl
  exact (T.contDiff.comp hd).locallyLipschitz

theorem normalVariation_perimeter (hn : 1 ≤ n) (hk : Model.body K)
    (hr : 0 < r) (hs : InnerSpheres K r) (hc : areaScale n c)
    (hψ : Continuous ψ) (hconc : ConcaveOn ℝ univ ψ) :
    let μ := (hausdorffMeasure ((n-1:ℕ):ℝ)).restrict (frontier K)
    Tendsto (fun t => ((Model.perimeter (normalVariation K ψ t)).toReal -
      (Model.perimeter K).toReal) / t)
      (𝓝[>] (0:ℝ)) (𝓝 (c * ∫ x, signedMean K x * ψ x ∂μ)) := by
  intro μ
  obtain ⟨L,F,hF,he⟩ := norm_extension_collar hn hk hr hs
  obtain ⟨p,hp,hsp,hpos,hm⟩ := exists_unit_kernel (volume : Measure (Model.X n))
  obtain ⟨H,hH,hbound,heq⟩ := exists_unit_retraction (Model.X n)
  let Y := fun s => H ∘ moll volume p F s
  have hy : ∀ᶠ s in 𝓝[>] (0:ℝ), ContDiff ℝ 1 (Y s) ∧ (∀ x, ‖Y s x‖ ≤ 1) ∧
      ∀ x, -(r/2) < signedSupport K x →
        ‖Y s x‖ = 1 ∧ ‖Y s x - gradient (signedSupport K) x‖ ≤ 2*(L:ℝ)*s := by
    have ht : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    have hsmall := ht.const_mul (L:ℝ)
    rw [mul_zero] at hsmall
    filter_upwards [self_mem_nhdsWithin,hsmall.eventually (gt_mem_nhds (half_pos one_pos))]
      with s hs' hl
    have hv := unit_moll hn hk hr hs hF he hp hsp hpos hm hH hbound heq (show 0 < s from hs')
    exact ⟨hv.1.of_le (by norm_num),hv.2.1,hv.2.2 hl.le⟩
  obtain ⟨h,hh,hscale,hsq⟩ := exists_calibration_scale
  have hpositive : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < h t := hh.eventually self_mem_nhdsWithin
  have hsml : ∀ᶠ t in 𝓝[>] (0:ℝ), h t ≤ 1 :=
    ((tendsto_nhdsWithin_iff.mp hh).1.eventually (gt_mem_nhds zero_lt_one)).mono
      (fun _ ht => ht.le)
  refine calibration_transfer hn hk hr hs hψ hconc hh hsq (by positivity) hy ?_
  refine moving_integral_limit (F := fun t => traceDiv (Y (h t))) hn hk hr hs hc
    hψ hconc hpositive hsml hscale ?_ ?_
  · intro E hE
    obtain ⟨B,hB⟩ := scaled_moll_trace_comp hF hp hsp hpos hm hH hE
    refine ⟨B,?_⟩
    filter_upwards [hpositive,hsml] with t ht ht'
    have hv := unit_moll hn hk hr hs hF he hp hsp hpos hm hH hbound heq ht
    exact ⟨trace_locallyLipschitz_of_two hv.1,hB _ ht ht'⟩
  · filter_upwards [unit_moll_trace_ae hn hk hr hs hF he hp hsp hpos hm hH heq] with x hx
    exact hx.comp hh

end Crossing.Contact
end
