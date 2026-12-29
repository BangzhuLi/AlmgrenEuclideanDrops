module

public import Frontier.HullRate

@[expose] public section

/-! One geometric threshold for the whole family of weights and fields. -/
open Set Filter MeasureTheory Metric LiMath.Analysis
open scoped Topology ContDiff NNReal ENNReal
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K : Set (Model.X n)} {p q u x y : Model.X n} {r t a b : ℝ}

variable {D A B : Set (Model.X n)} {d ψ f : Model.X n → ℝ} {W V : Model.X n → Model.X n}
variable {σ : Measure (Model.X n)} {c : ℝ}
open scoped Pointwise

theorem signed_layer_balance_uniform (hn : 1 ≤ n) (hk : Model.body K)
    (hr : 0 < r) (hs : InnerSpheres K r)
    (hg : GaussLaw K (gradient (signedSupport K)) volume σ)
    (hψ : LocallyLipschitz ψ) (a : ℝ) :
    let d := signedSupport K
    let R := layerRegion (K + closedBall 0 1) d ψ a
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ (f : Model.X n → ℝ) (W : Model.X n → Model.X n),
      Continuous f → LocallyLipschitz W →
      (∀ x, -(r/2) < signedSupport K x →
        inner ℝ (gradient (signedSupport K) x) (W x) = f x) →
      (∫ x in R t, f x) - (∫ x in K, f x) =
        t * (∫ x in R t, traceDiv (fun y => ψ y • W y) x) +
        a*t^2 * (∫ x in R t, traceDiv W x) -
        ((∫ x in R t, d x * traceDiv W x) - ∫ x in K, d x * traceDiv W x) := by
  intro d R
  let D := K + closedBall (0 : Model.X n) 1
  obtain ⟨hD,hsub,hroll,hfront⟩ := layer_ambient hk
  obtain ⟨τ,_,_,_,_,hG,_⟩ := signed_flux_measure hn hD zero_lt_one hroll
  have hd : LocallyLipschitz d := (signedSupport_lipschitz hn hk).locallyLipschitz
  filter_upwards [layer_gap hk hψ.continuous a zero_lt_one,
      layer_gap hk hψ.continuous a (half_pos hr)] with t ht ht'
  intro f W hf hw he
  have hzero : (∫ x in K, traceDiv (fun y => d y • W y) x) = 0 := by
    rw [(hg _ (layer_lip (layer_smul hd hw) hk)).2.2,
      skin_eq_frontier hk.1.isClosed hk.2.1 hk.2.2]
    refine (setIntegral_congr_fun isClosed_frontier.measurableSet
      (g := fun _ => (0:ℝ)) ?_).trans (by simp)
    intro x hx
    simp only [d,signedSupport_frontier hn hk hx,zero_smul,inner_zero_right]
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


end Crossing.Contact
end
