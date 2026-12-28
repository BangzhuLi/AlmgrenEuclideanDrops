import Frontier.TraceConvolution
import Frontier.TraceMeasure
import Frontier.SmoothGradient

/-! The Laplacian of a local convex representative can be tested
by differentiating a convolution of any matching extension. -/
open Set Filter Metric MeasureTheory
open scoped NNReal ENNReal Topology
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {k φ ψ : Model.X n → ℝ} {V : Set (Model.X n)}
  {m : Measure (Model.X n)} {y : Model.X n} {L : ℝ≥0}

theorem TraceMeasureOn.mono (h : TraceMeasureOn V ψ m)
    {U : Set (Model.X n)} (hu : U ⊆ V) : TraceMeasureOn U ψ m :=
  fun f hf hc hs => h f hf hc (hs.trans hu)

theorem TraceMeasureOn.replace (h : TraceMeasureOn V ψ m)
    (ho : IsOpen V) (he : EqOn ψ φ V) : TraceMeasureOn V φ m := by
  intro f hf hc hs
  have hi : (fun x => inner ℝ (gradient f x) (gradient φ x)) =
      (fun x => inner ℝ (gradient f x) (gradient ψ x)) := by
    funext x
    by_cases hx : x ∈ tsupport f
    · have he' : ψ =ᶠ[𝓝 x] φ := he.eventuallyEq_of_mem (ho.mem_nhds (hs hx))
      unfold gradient
      rw [he'.fderiv_eq]
    simp only [gradient,fderiv_of_notMem_tsupport ℝ hx,map_zero,inner_zero_left]
  rw [hi]
  exact h f hf hc hs

theorem TraceMeasureOn.convolution (h : TraceMeasureOn V ψ m)
    (hi : LocallyIntegrable (gradient ψ) volume)
    (hk : ContDiff ℝ 1 k) (hc : HasCompactSupport k)
    (hs : tsupport (fun x => k (y-x)) ⊆ V) :
    (∫ x, k (y-x) ∂m) = LinearMap.trace ℝ (Model.X n)
      (fderiv ℝ (fun z => ∫ x, k (z-x) • gradient ψ x) y).toLinearMap := by
  have ht : ContDiff ℝ 1 (fun x => k (y-x)) :=
    hk.comp (contDiff_const.sub contDiff_id)
  have hu : HasCompactSupport (fun x => k (y-x)) :=
    hc.comp_homeomorph (Homeomorph.subLeft y)
  rw [(h _ ht hu hs).2,convolution_trace_derivative hi hk hc,← integral_neg]
  apply integral_congr_ae
  filter_upwards with x
  have hd : HasFDerivAt (fun z => k (y-z))
      ((fderiv ℝ k (y-x)).comp (-(ContinuousLinearMap.id ℝ (Model.X n)))) x :=
    (hk.differentiable one_ne_zero (y-x)).hasFDerivAt.comp x
      ((hasFDerivAt_id (𝕜 := ℝ) x).const_sub y)
  rw [inner_gradient_left,hd.fderiv,ContinuousLinearMap.comp_apply,
    neg_apply,ContinuousLinearMap.id_apply,map_neg,neg_neg]

end Crossing.Contact
end
