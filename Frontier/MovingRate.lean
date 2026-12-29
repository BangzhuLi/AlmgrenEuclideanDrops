module

public import Frontier.LayerError
public import Frontier.MovingSandwich

@[expose] public section

/-! A scale-dependent right derivative. The auxiliary vector fields and
their divergences are controlled after multiplication by the scale. -/
open Set Filter MeasureTheory Metric LiMath.Analysis
open scoped Topology ContDiff NNReal ENNReal
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K : Set (Model.X n)} {p q u x y : Model.X n} {r t a b : ℝ}

variable {D A B : Set (Model.X n)} {d ψ f : Model.X n → ℝ} {W V : Model.X n → Model.X n}
variable {σ : Measure (Model.X n)} {c : ℝ}
open scoped Pointwise

variable {F : ℝ → Model.X n → ℝ} {h : ℝ → ℝ} {M B b : ℝ}

private theorem scaled_residual {s t x y C : ℝ} (hs : 0 < s) (ht : 0 < t)
    (he : |s*x-t*(s*y)| ≤ C*t^2) : |x/t-y| ≤ C*(t/s) := by
  apply le_of_mul_le_mul_left _ (mul_pos hs ht)
  rw [← abs_of_pos (mul_pos hs ht),← abs_mul]
  rw [abs_of_pos (mul_pos hs ht)]
  rw [show s*t*(x/t-y) = s*x-t*(s*y) by field_simp]
  exact he.trans_eq (by field_simp)

theorem moving_hull_rate (hn : 1 ≤ n) (hk : Model.body K)
    (hr : 0 < r) (hs : InnerSpheres K r)
    (hg : GaussLaw K (gradient (signedSupport K)) volume σ)
    (hψ : Continuous ψ) (hconc : ConcaveOn ℝ univ ψ)
    (hpos : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < h t)
    (hscale : Tendsto (fun t => t / h t) (𝓝[>] (0:ℝ)) (𝓝 0))
    (hM : 0 ≤ M) (hB : 0 ≤ B)
    (hf : ∀ᶠ t in 𝓝[>] (0:ℝ), Continuous (F t) ∧
      ∀ x ∈ K + closedBall 0 1, |F t x| ≤ M)
    (hw : ∀ᶠ t in 𝓝[>] (0:ℝ), ∃ W : Model.X n → Model.X n, LocallyLipschitz W ∧
      (∀ x, -(r/2) < signedSupport K x →
        inner ℝ (gradient (signedSupport K) x) (W x) = h t * F t x) ∧
      ∀ x ∈ K + closedBall 0 1, |traceDiv W x| ≤ B ∧ |traceDiv (fun y => ψ y • W y) x| ≤ B)
    (hboundary : Tendsto (fun t => ∫ x in frontier K, ψ x * F t x ∂σ)
      (𝓝[>] (0:ℝ)) (𝓝 b)) :
    Tendsto (fun t => ((∫ x in normalVariation K ψ t, F t x) - ∫ x in K, F t x) / t)
      (𝓝[>] (0:ℝ)) (𝓝 b) := by
  refine moving_hull_transfer hn hk hr hs hg hψ hconc hM hf ?_
  intro a R
  have hl : LocallyLipschitz ψ := by simpa using hconc.neg.locallyLipschitz.neg
  obtain ⟨C,_,hC⟩ := signed_layer_error hn hk hr hs hg hl a
  have herr : Tendsto (fun t => ((∫ x in R t, F t x) - ∫ x in K, F t x) / t -
      (∫ x in frontier K, ψ x * F t x ∂σ)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hl' := hscale.const_mul (C*B)
    rw [mul_zero] at hl'
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hl'
    filter_upwards [hC,hpos,hf,hw,self_mem_nhdsWithin] with t hct hpt hft hwt ht
    obtain ⟨W,hW,he,hb⟩ := hwt
    have hq := hct (fun x => h t * F t x) W B (continuous_const.mul hft.1) hW hB he hb
    rw [Real.norm_eq_abs]
    apply scaled_residual hpt ht
    have heq : (fun x => ψ x * (h t * F t x)) = (fun x => h t * (ψ x * F t x)) :=
      funext fun x => mul_left_comm _ _ _
    rw [heq,integral_const_mul,integral_const_mul,integral_const_mul,← mul_sub] at hq
    exact hq
  simpa only [sub_add_cancel,zero_add] using herr.add hboundary

end Crossing.Contact
end
