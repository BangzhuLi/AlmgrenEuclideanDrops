module

public import Frontier.NormalTrace
public import Frontier.SurfaceRademacher
public import Frontier.SignedLimit

@[expose] public section

/-! Mean curvature on the boundary of a convex minimizer. The trace
uses the outward normal and is not divided by n-1. -/
open Set Filter Metric
open scoped Topology ContDiff
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K : Set (Model.X n)} {p q u x y : Model.X n} {r t : ℝ}

open MeasureTheory MeasureTheory.Measure

/-- The value is used only at surface-a.e. differentiability points. -/
def signedMean (K : Set (Model.X n)) (x : Model.X n) : ℝ :=
  Model.divField (gradient (signedSupport K)) x

theorem signedTrace_ae (hn : 1 ≤ n) (hk : Model.body K) (hr : 0 < r)
    (h : InnerSpheres K r) :
    let V := gradient (signedSupport K)
    ∀ᵐ x ∂(hausdorffMeasure ((n-1 : ℕ) : ℝ)).restrict (frontier K),
      DifferentiableAt ℝ V x ∧ Outer K x (V x) ∧
      LinearMap.trace ℝ (Model.X n) ((fderiv ℝ V x).toLinearMap * P (V x)) = signedMean K x ∧
      Model.divField (Model.normal (signedSupport K)) x = signedMean K x ∧
      Tendsto (fun s => signedTrace K s x) (𝓝[≠] (0:ℝ)) (𝓝 (signedMean K x)) := by
  let d := signedSupport K
  let V := gradient d
  let U := {z | -(r/2) < d z}
  obtain ⟨hc,hm,_⟩ := signed_collar hn hk hr h
  have ho : IsOpen U := isOpen_lt continuous_const (continuous_signedSupport hn hk)
  filter_upwards [ae_restrict_mem isClosed_frontier.measurableSet,signedGradient_ae hn hk hr h]
    with x hx hd
  have hx' : x ∈ U := by
    change -(r/2) < signedSupport K x
    rw [signedSupport_frontier hn hk hx]
    linarith
  have hu : ∀ᶠ z in 𝓝 x, ‖V z‖ = 1 := (ho.eventually_mem hx').mono
    (fun z hz => (hm z hz).1)
  have he : Model.normal d =ᶠ[𝓝 x] V := by
    filter_upwards [hu] with z hz
    change ‖V z‖⁻¹ • V z = V z
    rw [hz,inv_one,one_smul]
  refine ⟨hd,?_,trace_unit_eq_divField hd hu,?_,?_⟩
  · simpa only [signedSupport_frontier hn hk hx,zero_smul,sub_zero] using
      signedMax_outer hk (hm x hx')
  · unfold signedMean Model.divField
    rw [he.fderiv_eq]
  · have ha : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ d y := by
      filter_upwards [ho.mem_nhds hx'] with y hy
      exact (hc.differentiableOn (by decide) y hy).differentiableAt (ho.mem_nhds hy)
    have ht := signedTrace_tendsto hn hk hx ha hd.hasFDerivAt
    simpa [signedMean,Model.divField,EuclideanSpace.inner_single_right] using ht

theorem convex_min_regular {g : Model.X n → ℝ} {v : ℝ} (hn : 1 ≤ n) (hv : 0 < v)
    (hg : Model.potential g) (hm : Model.convexMin g v K) :
    ∃ r : ℝ, 0 < r ∧ InnerSpheres K r ∧
      (∀ p ∈ frontier K, ∃ u, Outer K p u ∧ RollingChart K r p u (fibreLevel K u)) ∧
      ContDiffOn ℝ 1 (signedSupport K) {x | -(r/2) < signedSupport K x} ∧
      (∀ x ∈ frontier K, ∀ s : ℝ, signedTrace K s x ∈ Icc 0 ((n:ℝ)/r)) ∧
      ∀ᵐ x ∂(hausdorffMeasure ((n-1 : ℕ) : ℝ)).restrict (frontier K),
        Tendsto (fun s => signedTrace K s x) (𝓝[≠] (0:ℝ)) (𝓝 (signedMean K x)) := by
  obtain ⟨r,hr,h,hch⟩ := convex_min_charts hn hv hg hm
  refine ⟨r,hr,h,hch,(signed_collar hn hm.1 hr h).1,fun _ hx => signedTrace_bound hn hm.1 hr h hx,?_⟩
  exact (signedTrace_ae hn hm.1 hr h).mono fun _ hx => hx.2.2.2.2

end Crossing.Contact
end
