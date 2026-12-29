module

public import Frontier.TubeFoot
public import Frontier.TubeShift

@[expose] public section

/-! A quantitative Euler residual for volume-a.e. point in the normal tube. -/
open Set Filter MeasureTheory Metric LiMath.Analysis
open MeasureTheory.Measure
open scoped Topology ContDiff NNReal ENNReal Pointwise
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K : Set (Model.X n)} {p u x : Model.X n} {r t b : ℝ}
variable {g : Model.X n → ℝ} {v a : ℝ}

theorem signed_tube_lipschitz (hn : 1 ≤ n) (hk : Model.body K)
    (hr : 0 < r) (hs : InnerSpheres K r) (hg : LocallyLipschitz g) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x, |signedSupport K x| < r/4 →
      |g x - g (normalFoot K x)| ≤ L * ‖x - normalFoot K x‖ := by
  let D := K + closedBall (0 : Model.X n) (r/4)
  have hc : IsCompact D := hk.1.add (isCompact_closedBall _ _)
  obtain ⟨L,hL⟩ := hg.locallyLipschitzOn.exists_lipschitzOnWith_of_compact hc
  refine ⟨L,L.coe_nonneg,?_⟩
  intro x hx
  have h : -(r/2) < signedSupport K x := by linarith [(abs_lt.mp hx).1]
  have hp : normalFoot K x ∈ K := hk.1.isClosed.closure_subset
    (frontier_subset_closure (normalFoot_collar hn hk hr hs h).1)
  have hy : normalFoot K x ∈ D := ⟨_,hp,0,by rw [mem_closedBall,dist_self]; positivity,add_zero _⟩
  have hz : x ∈ D := by
    refine ⟨_,hp,x - normalFoot K x,?_,by abel⟩
    have hu := ((signed_collar hn hk hr hs).2.1 x h).1
    rw [mem_closedBall,dist_zero_right,normalFoot,sub_sub_cancel,norm_smul,hu,
      mul_one,Real.norm_eq_abs]
    exact hx.le
  simpa only [dist_eq_norm,Real.norm_eq_abs] using hL.dist_le_mul _ hz _ hy

/-- A point and its normal foot are simultaneously good, for ambient volume. -/
theorem signed_normal_ae_pair (hn : 1 ≤ n) (hk : Model.body K)
    (hr : 0 < r) (hs : InnerSpheres K r)
    (he : ∀ᵐ p ∂(hausdorffMeasure ((n-1:ℕ):ℝ)).restrict (frontier K),
      signedMean K p + g p = a) :
    ∀ᵐ x ∂volume, -(r/2) < signedSupport K x →
      DifferentiableAt ℝ (gradient (signedSupport K)) x ∧
      DifferentiableAt ℝ (gradient (signedSupport K)) (normalFoot K x) ∧
      signedMean K (normalFoot K x) + g (normalFoot K x) = a := by
  obtain ⟨L,F,hL,hF⟩ := norm_extension_collar hn hk hr hs
  filter_upwards [normalFoot_ae_collar hn hk hr hs ((signedGradient_ae hn hk hr hs).and he),
    hL.ae_differentiableAt (μ := volume)] with x hp hx hd
  have eq : F =ᶠ[𝓝 x] gradient (signedSupport K) := by
    filter_upwards [(isOpen_lt continuous_const (continuous_signedSupport hn hk)).eventually_mem hd]
      with y hy
    exact hF y hy
  exact ⟨hx.congr_of_eventuallyEq eq.symm,hp hd⟩

theorem signed_euler_tube_ae (hn : 1 ≤ n) (hk : Model.body K)
    (hr : 0 < r) (hs : InnerSpheres K r) (hg : LocallyLipschitz g)
    (he : ∀ᵐ p ∂(hausdorffMeasure ((n-1:ℕ):ℝ)).restrict (frontier K),
      signedMean K p + g p = a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ x ∂volume.restrict {x | |signedSupport K x| < r/4},
      DifferentiableAt ℝ (gradient (signedSupport K)) x ∧
      |signedMean K x + g x - a| ≤ C * |signedSupport K x| := by
  obtain ⟨L,hL,hg'⟩ := signed_tube_lipschitz hn hk hr hs hg
  refine ⟨(n : ℝ) * (2/r)^2 + L,by positivity,?_⟩
  apply (ae_restrict_iff' (isOpen_lt (continuous_signedSupport hn hk).abs
    (continuous_const (y := r/4))).measurableSet).mpr
  filter_upwards [signed_normal_ae_pair hn hk hr hs he] with x hx hd
  have hu : -(r/2) < signedSupport K x := by linarith [(abs_lt.mp hd).1]
  obtain ⟨h₁,h₂,h₃⟩ := hx hu
  exact ⟨h₁,signed_euler_error_of_foot hn hk hr hs hu h₁ h₂ h₃ (hg' x hd)⟩

theorem convex_min_euler_tube (hn : 1 ≤ n) (hv : 0 < v)
    (hg : Model.potential g) (hm : Model.convexMin g v K) :
    ∃ r : ℝ, 0 < r ∧ InnerSpheres K r ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ x ∂volume.restrict {x | |signedSupport K x| < r/4},
        DifferentiableAt ℝ (gradient (signedSupport K)) x ∧
        |signedMean K x + g x - surfacePressure K g| ≤ C * |signedSupport K x| := by
  obtain ⟨r,hr,hs,_⟩ := convex_min_regular hn hv hg hm
  exact ⟨r,hr,hs,signed_euler_tube_ae hn hm.1 hr hs hg.1.locallyLipschitz
    (convex_min_prescribed_ae hn hv hg hm)⟩

end Crossing.Contact
end
