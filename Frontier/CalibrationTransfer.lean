module

public import Frontier.CalibrationScale
public import Frontier.MovingIntegral

@[expose] public section

/-! Calibrate the old body and its deformation with the same test. -/
open Set Filter MeasureTheory Metric LiMath.Analysis
open scoped Topology ContDiff NNReal ENNReal
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K : Set (Model.X n)} {p q u x y : Model.X n} {r t a b : ℝ}

variable {D A B : Set (Model.X n)} {d ψ f : Model.X n → ℝ} {W V : Model.X n → Model.X n}
variable {σ : Measure (Model.X n)} {c : ℝ}
open scoped Pointwise

open MeasureTheory.Measure
variable {Y : ℝ → Model.X n → Model.X n} {B b : ℝ}

theorem calibration_transfer (hn : 1 ≤ n) (hk : Model.body K)
    (hr : 0 < r) (hs : InnerSpheres K r)
    (hψ : Continuous ψ) (hconc : ConcaveOn ℝ univ ψ)
    {h : ℝ → ℝ} (hzero : Tendsto h (𝓝[>] (0:ℝ)) (𝓝[>] (0:ℝ)))
    (hsq : ∀ C B : ℝ, Tendsto (fun t => (C*t + B*h t)^2/t) (𝓝[>] (0:ℝ)) (𝓝 0))
    (hB : 0 ≤ B)
    (hy : ∀ᶠ s in 𝓝[>] (0:ℝ), ContDiff ℝ 1 (Y s) ∧ (∀ x, ‖Y s x‖ ≤ 1) ∧
      ∀ x, -(r/2) < signedSupport K x →
        ‖Y s x‖ = 1 ∧ ‖Y s x - gradient (signedSupport K) x‖ ≤ B*s)
    (hI : Tendsto (fun t =>
        ((∫ x in normalVariation K ψ t, traceDiv (Y (h t)) x) -
         ∫ x in K, traceDiv (Y (h t)) x) / t) (𝓝[>] (0:ℝ)) (𝓝 b)) :
    Tendsto (fun t => ((Model.perimeter (normalVariation K ψ t)).toReal -
      (Model.perimeter K).toReal) / t) (𝓝[>] (0:ℝ)) (𝓝 b) := by
  obtain ⟨C,hC,hg⟩ := eventually_variation_perimeter_error hn hk hr hs hψ hconc
  have ht0 : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hct := ht0.const_mul C
  rw [mul_zero] at hct
  have hd := hct.add ((tendsto_nhdsWithin_iff.mp hzero).1.const_mul B)
  rw [mul_zero,add_zero] at hd
  refine perimeter_squeeze (δ := fun t => C*t+B*h t) hI (hsq C B) ?_
  filter_upwards [hg,hzero.eventually hy,hzero.eventually self_mem_nhdsWithin,
    hct.eventually (gt_mem_nhds (half_pos hr)),hd.eventually (gt_mem_nhds zero_lt_one),
    self_mem_nhdsWithin] with t ht hy' hh hc hd' ht'
  obtain ⟨hys,hball,hunit⟩ := hy'
  have hp : 0 < t := ht'
  have hh' : 0 < h t := hh
  have hsub : 0 ≤ B*h t := mul_nonneg hB hh'.le
  have hct' : 0 < C*t := mul_pos hC hp
  have hb : C*t+B*h t < 1 := hd'
  have hm := ht.2.2 (Y (h t)) hys hball (B*h t) hsub hb (by
    intro x hx
    have hx' := (abs_lt.mp (lt_of_le_of_lt hx hc)).1
    rw [norm_sub_rev]
    exact hunit x hx')
  refine ⟨hm.1,hm.2,perimeter_error_of_tilt hk hys hball
    (add_pos_of_pos_of_nonneg hct' hsub) hb ?_⟩
  intro x u hu
  have hx : -(r/2) < signedSupport K x := by
    rw [signedSupport_frontier hn hk (outer_on_frontier hu)]
    exact neg_lt_zero.mpr (half_pos hr)
  rw [← signedSupport_gradient_outer hn hk hr hs hu,norm_sub_rev]
  exact ⟨(hunit x hx).1, (hunit x hx).2.trans (le_add_of_nonneg_left hct'.le)⟩

end Crossing.Contact
end
