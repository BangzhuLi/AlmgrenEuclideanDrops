module

public import Frontier.LayerDifference
public import Frontier.VariationRepair
public import Frontier.VariationEnclosure
public import Frontier.LayerSandwich

@[expose] public section

/-! First variations for weighted volume of the actual convex hull.
The weight and speed may both change sign. -/
open Set Filter MeasureTheory Metric LiMath.Analysis
open scoped Topology ContDiff NNReal ENNReal
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K : Set (Model.X n)} {p q u x y : Model.X n} {r t a b : ℝ}
variable {D : Set (Model.X n)} {d ψ f : Model.X n → ℝ} {W V : Model.X n → Model.X n}

open scoped Pointwise
variable {σ : Measure (Model.X n)}

/-- Exact identity on either of the two comparison sublevels. -/
theorem signed_layer_balance (hn : 1 ≤ n) (hk : Model.body K)
    (hr : 0 < r) (hs : InnerSpheres K r)
    (hg : GaussLaw K (gradient (signedSupport K)) volume σ)
    (hψ : LocallyLipschitz ψ) (hf : Continuous f)
    (hw : LocallyLipschitz W)
    (he : ∀ x, -(r/2) < signedSupport K x →
        inner ℝ (gradient (signedSupport K) x) (W x) = f x) (a : ℝ) :
    let d := signedSupport K
    let R := layerRegion (K + closedBall 0 1) d ψ a
    ∀ᶠ t in 𝓝[>] (0:ℝ),
      (∫ x in R t, f x) - (∫ x in K, f x) =
        t * (∫ x in R t, traceDiv (fun y => ψ y • W y) x) +
        a*t^2 * (∫ x in R t, traceDiv W x) -
        ((∫ x in R t, d x * traceDiv W x) - ∫ x in K, d x * traceDiv W x) := by
  intro d R
  let D := K + closedBall (0 : Model.X n) 1
  obtain ⟨hD,hsub,hroll,hfront⟩ := layer_ambient hk
  obtain ⟨τ,_,_,_,_,hG,_⟩ := signed_flux_measure hn hD zero_lt_one hroll
  have hd : LocallyLipschitz d := (signedSupport_lipschitz hn hk).locallyLipschitz
  have hzero : (∫ x in K, traceDiv (fun y => d y • W y) x) = 0 := by
    rw [(hg _ (layer_lip (layer_smul hd hw) hk)).2.2,
      skin_eq_frontier hk.1.isClosed hk.2.1 hk.2.2]
    refine (setIntegral_congr_fun isClosed_frontier.measurableSet
      (g := fun _ => (0:ℝ)) ?_).trans (by simp)
    intro x hx
    simp only [d,signedSupport_frontier hn hk hx,zero_smul,inner_zero_right]
  filter_upwards [layer_gap hk hψ.continuous a zero_lt_one,
      layer_gap hk hψ.continuous a (half_pos hr)] with t ht ht'
  have hbound (x) (hx : x ∈ frontier D) : t * ψ x + a*t^2 ≤ d x :=
    (le_abs_self _).trans ((ht x (hD.1.isClosed.frontier_subset hx)).le.trans (hfront x hx))
  have hnear (x) (hx : x ∈ symmDiff (R t) K) : -(r/2) < d x := by
    rcases hx with ⟨_,h⟩|⟨h,h'⟩
    · have hpos : 0 < d x := lt_of_not_ge (mt (signedSupport_nonpos_iff hn hk).mp h)
      exact (neg_lt_zero.mpr (half_pos hr)).trans hpos
    · have hD' := hsub h
      exact (abs_lt.mp (ht' x hD')).1.trans (lt_of_not_ge fun hle => h' ⟨hD',hle⟩)
  have hm := layerRegion_measurable hD.1 hd.continuous hψ.continuous a t
  have h := layer_collar_difference hn hk hr hs hD hsub hG hf hw he hm inter_subset_left hnear
  have hmain := layer_trace_integral hD hG hd hψ hw t (a*t^2) hbound
  dsimp only at h hmain
  refine h.trans ?_
  rw [hzero,sub_zero]
  exact congrArg (fun z => z - ((∫ x in R t, d x * traceDiv W x) -
    ∫ x in K, d x * traceDiv W x)) hmain

theorem layer_field_flux (hn : 1 ≤ n) (hk : Model.body K) (hr : 0 < r)
    (hg : GaussLaw K (gradient (signedSupport K)) volume σ)
    (hψ : LocallyLipschitz ψ) (hw : LocallyLipschitz W)
    (he : ∀ x, -(r/2) < signedSupport K x →
        inner ℝ (gradient (signedSupport K) x) (W x) = f x) :
    (∫ x in K, traceDiv (fun y => ψ y • W y) x) = ∫ y in frontier K, ψ y * f y ∂σ := by
  rw [(hg _ (layer_lip (layer_smul hψ hw) hk)).2.2,
    skin_eq_frontier hk.1.isClosed hk.2.1 hk.2.2]
  apply setIntegral_congr_fun isClosed_frontier.measurableSet
  intro x hx
  dsimp only
  rw [real_inner_smul_right,he x (by rw [signedSupport_frontier hn hk hx]; linarith)]

/-- The quadratic shift is arbitrary. It disappears from the right derivative. -/
theorem signed_layer_first_variation (hn : 1 ≤ n) (hk : Model.body K)
    (hr : 0 < r) (hs : InnerSpheres K r)
    (hg : GaussLaw K (gradient (signedSupport K)) volume σ)
    (hψ : LocallyLipschitz ψ) (hf : LocallyLipschitz f) (a : ℝ) :
    let R := layerRegion (K + closedBall 0 1) (signedSupport K) ψ a
    Tendsto (fun t => ((∫ x in R t, f x) - ∫ x in K, f x) / t)
      (𝓝[>] (0:ℝ)) (𝓝 (∫ y in frontier K, ψ y * f y ∂σ)) := by
  intro R
  obtain ⟨W,hw,he⟩ := layer_field hn hk hr hs hf
  obtain ⟨hD,hsub,hroll,_⟩ := layer_ambient hk
  obtain ⟨τ,_,_,_,_,hG,_⟩ := signed_flux_measure hn hD zero_lt_one hroll
  let d := signedSupport K
  have heq : ∀ x, x ∈ K ↔ d x ≤ 0 := fun _ => (signedSupport_nonpos_iff hn hk).symm
  have hd : Continuous d := continuous_signedSupport hn hk
  have hz : volume {x | d x = 0} = 0 := by
    rw [show {x | d x = 0} = frontier K from Set.ext (fun _ => signedSupport_zero_iff hn hk)]
    exact hk.2.1.addHaar_frontier volume
  have hconv {U : Model.X n → Model.X n} (hu : LocallyLipschitz U) :
      Tendsto (fun t => ∫ x in R t, traceDiv U x) (𝓝[>] (0:ℝ))
        (𝓝 (∫ x in K, traceDiv U x)) :=
    tendsto_nhdsWithin_of_tendsto_nhds
      (layerRegion_integral_tendsto hD.1 hsub hk.1.measurableSet heq hd hψ.continuous hz a
        (layer_integrable hD hG hu))
  have hsmall := layerRegion_moment_tendsto hD.1 hsub hk.1.measurableSet heq hd hψ.continuous a
    (layer_integrable hD hG hw)
  have hmain := hconv (layer_smul hψ hw)
  have htend : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have h := (hmain.add ((htend.const_mul a).mul (hconv hw))).sub hsmall
  rw [mul_zero,zero_mul,add_zero,sub_zero,layer_field_flux hn hk hr hg hψ hw he] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin,
    signed_layer_balance hn hk hr hs hg hψ hf.continuous hw he a] with t ht hbal
  have hne : t ≠ 0 := (show 0 < t from ht).ne'
  rw [hbal]
  unfold R d
  field_simp

end Crossing.Contact
end
