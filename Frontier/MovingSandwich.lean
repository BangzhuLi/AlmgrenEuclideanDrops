module

public import Frontier.HullRate

@[expose] public section

/-! Hull transfer for bounded time-dependent weights. -/
open Set Filter MeasureTheory Metric LiMath.Analysis
open scoped Topology ContDiff NNReal ENNReal
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K : Set (Model.X n)} {p q u x y : Model.X n} {r t a b : ℝ}

variable {D A B : Set (Model.X n)} {d ψ f : Model.X n → ℝ} {W V : Model.X n → Model.X n}
variable {σ : Measure (Model.X n)} {c : ℝ}
open scoped Pointwise

variable {F : ℝ → Model.X n → ℝ} {b M : ℝ}
variable {L H U : ℝ → Set (Model.X n)}

theorem moving_sandwich (hD : IsCompact D) (hM : 0 ≤ M)
    (hb : ∀ᶠ t in 𝓝[>] (0:ℝ), Continuous (F t) ∧ ∀ x ∈ D, |F t x| ≤ M)
    (h : ∀ᶠ t in 𝓝[>] (0:ℝ), MeasurableSet (L t) ∧
      L t ⊆ U t ∧ U t ⊆ H t ∧ H t ⊆ D)
    (hL : Tendsto (fun t => ((∫ x in L t, F t x) - ∫ x in K, F t x) / t)
      (𝓝[>] (0 : ℝ)) (𝓝 b)) {m : ℝ}
    (hl : Tendsto (fun t => (volume.real (L t) - volume.real K) / t)
      (𝓝[>] (0 : ℝ)) (𝓝 m))
    (hh : Tendsto (fun t => (volume.real (H t) - volume.real K) / t)
      (𝓝[>] (0 : ℝ)) (𝓝 m)) :
    Tendsto (fun t => ((∫ x in U t, F t x) - ∫ x in K, F t x) / t)
      (𝓝[>] (0 : ℝ)) (𝓝 b) := by
  have hgap : Tendsto
      (fun t => M * ((volume.real (H t) - volume.real (L t)) / t))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [← sub_div, sub_sub_sub_cancel_right, sub_self, mul_zero] using
      (hh.sub hl).const_mul M
  have hsmall : Tendsto
      (fun t => ((∫ x in U t, F t x) - ∫ x in L t, F t x) / t)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hgap
    filter_upwards [h,hb,self_mem_nhdsWithin] with t ht hb' ht'
    obtain ⟨hA,hAB,hBE,hED⟩ := ht
    have ht0 : 0 < t := ht'
    have hfin : volume (H t) < ⊤ := (measure_mono hED).trans_lt hD.measure_lt_top
    have hBD := hBE.trans hED
    have hi : IntegrableOn (F t) D volume := hb'.1.continuousOn.integrableOn_compact hD
    have hbound := layer_integral_abs_sub_le hA hAB hBE hfin
      (hi.mono_set hBD) hM
      (fun x hx => by rw [Real.norm_eq_abs]; exact hb'.2 x (hBD hx.1))
    rw [Real.norm_eq_abs, abs_div, abs_of_pos ht0, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right hbound ht0.le
  simpa only [← add_div, sub_add_sub_cancel, zero_add] using hsmall.add hL

theorem moving_hull_transfer (hn : 1 ≤ n) (hk : Model.body K)
    (hr : 0 < r) (hs : InnerSpheres K r)
    (hg : GaussLaw K (gradient (signedSupport K)) volume σ)
    (hψ : Continuous ψ) (hconc : ConcaveOn ℝ univ ψ)
    (hM : 0 ≤ M)
    (hb : ∀ᶠ t in 𝓝[>] (0:ℝ), Continuous (F t) ∧
      ∀ x ∈ K + closedBall 0 1, |F t x| ≤ M)
    (hlow : ∀ a : ℝ,
      let R := layerRegion (K + closedBall 0 1) (signedSupport K) ψ a
      Tendsto (fun t => ((∫ x in R t, F t x) - ∫ x in K, F t x) / t)
        (𝓝[>] (0:ℝ)) (𝓝 b)) :
    Tendsto (fun t => ((∫ x in normalVariation K ψ t, F t x) - ∫ x in K, F t x) / t)
      (𝓝[>] (0:ℝ)) (𝓝 b) := by
  have hl : LocallyLipschitz ψ := by simpa using hconc.neg.locallyLipschitz.neg
  let D := K + closedBall (0 : Model.X n) 1
  let R := layerRegion D (signedSupport K) ψ
  obtain ⟨hD,_⟩ := layer_ambient hk
  obtain ⟨N,_,_,hen⟩ := eventually_variation_enclosure hn hk hr hs hψ hconc
  let A := 2*N*N
  have hvol (a : ℝ) : Tendsto (fun t => (volume.real (R a t) - volume.real K)/t)
      (𝓝[>] (0:ℝ)) (𝓝 (∫ y in frontier K, ψ y ∂σ)) := by
    simpa only [setIntegral_one_eq_measureReal,mul_one] using
      signed_layer_first_variation hn hk hr hs hg hl (LocallyLipschitz.const (1:ℝ)) a
  refine moving_sandwich hD.1 hM hb ?_ (hlow (-A)) (hvol (-A)) (hvol A)
  have hout := normalVariation_eventually_subset hn hk hr hs hψ.continuousOn
  filter_upwards [hen,hout.filter_mono nhdsWithin_le_nhds] with t he hsub
  have hm := layerRegion_measurable hD.1 (continuous_signedSupport hn hk) hψ
  obtain ⟨hlo,hhi⟩ := he.2.2 A le_rfl
  refine ⟨hm _ _,?_,?_,inter_subset_left⟩
  · rintro x ⟨_,hx⟩
    apply hlo
    change signedSupport K x ≤ t * ψ x + -A * t^2 at hx
    change signedSupport K x - t * ψ x ≤ -(A * t^2)
    linarith only [hx]
  · intro x hx
    refine ⟨hsub hx,?_⟩
    have hb' : signedSupport K x - t * ψ x ≤ A * t^2 := hhi hx
    change signedSupport K x ≤ t * ψ x + A * t^2
    linarith only [hb']

end Crossing.Contact
end
