import Frontier.KernelHalf

/-! Pointwise limits of averaging kernels in the inverse perimeter test. -/
open Set Filter Metric MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {E : Set (Model.X n)} {x w : Model.X n} {r δ ε L : ℝ}
    {k : Model.X n → ℝ}

theorem integral_drop_strip {S : Set (Model.X n)} (hS : MeasurableSet S)
    (hi : Integrable k volume) (hp : ∀ y, 0 ≤ k y) (E : Set (Model.X n)) :
    |(∫ y in E, k y) - (∫ y in E, Sᶜ.indicator k y)| ≤ ∫ y in S, k y := by
  rw [integral_indicator hS.compl]
  have h := integral_add_compl hS (hi.integrableOn (s := E))
  rw [← h,add_sub_cancel_right,abs_of_nonneg (integral_nonneg fun y => hp y)]
  rw [Measure.restrict_restrict hS]
  exact setIntegral_mono_set hi.integrableOn (ae_of_all _ hp)
    (ae_of_all _ fun _ hy => hy.1)

/-- The half mass is pointwise on the reduced boundary. No null
exceptional set is discarded for the singular trace measure. -/
theorem reduced_kernel_half (hn : 1 ≤ n) (he : Model.finitePerimeter E)
    (hv : volume E ≠ ⊤) (hx : x ∈ reducedBoundary E)
    (hk : Continuous k) (hs : Function.support k ⊆ ball 0 1)
    (hp : ∀ z, 0 ≤ k z) (heven : ∀ z, k (-z) = k z) (hm : ∫ z, k z = 1) :
    Tendsto (fun r : ℝ => ∫ y in E, localKernel k x r y) (𝓝[>] 0) (𝓝 (1/2)) := by
  let w := outerNormal E x
  have hw : ‖w‖ = 1 := (reduced_normal_limit hx).1
  have hcs := HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall 0 1) (hs.trans ball_subset_closedBall)
  have hi := hk.integrable_of_hasCompactSupport (μ := volume) hcs
  obtain ⟨L,hL⟩ := hcs.exists_bound_of_continuous hk
  have hl : 0 < L+1 := by linarith [(norm_nonneg _).trans (hL 0)]
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  have ht := (kernel_strip_limit hw hi).eventually_lt_const (by positivity : 0 < ε/4)
  have hpδ : ∀ᶠ d : ℝ in 𝓝[>] 0, 0 < d := self_mem_nhdsWithin
  obtain ⟨δ,hd,hd',hδ⟩ := (hpδ.and
    (((eventually_lt_nhds (zero_lt_one : (0:ℝ)<1)).filter_mono nhdsWithin_le_nhds).and ht)).exists
  change 0 < δ at hd
  filter_upwards [self_mem_nhdsWithin,
    reduced_scaled_test hn he hv hx hd hd'.le hl (show 0 < ε/4 by positivity)] with r hr h
  change 0 < r at hr
  let S := {y | |inner ℝ w (y-x)| < δ*r}
  have hS : MeasurableSet S := (isOpen_lt (by fun_prop :
    Continuous fun y => |inner ℝ w (y-x)|) continuous_const).measurableSet
  let H := {y | inner ℝ w (y-x) < 0}
  let D := Sᶜ.indicator (localKernel k x r)
  have hri := localKernel_integrable hr hk hs x
  have hrp (y) : 0 ≤ localKernel k x r y := div_nonneg (hp _) (by positivity)
  have htE := integral_drop_strip hS hri hrp E
  have htH := integral_drop_strip hS hri hrp H
  have ha : (∫ y in S, localKernel k x r y) < ε/4 := by
    rw [localKernel_strip hr]
    exact hδ
  have hdD : Measurable D := by
    apply Measurable.indicator _ hS.compl
    unfold localKernel
    fun_prop
  have hsD : Function.support D ⊆ ball x (6*r) := by
    intro y hy
    have hD : y ∈ Function.support (localKernel k x r) := by
      intro hz
      apply hy
      simp [D,Set.indicator,hz]
    exact ball_subset_ball (by linarith : r ≤ 6*r) (localKernel_support hr hs x hD)
  have hzD (y : Model.X n) (hy : |inner ℝ w (y-x)| < δ*r) : D y = 0 :=
    Set.indicator_of_notMem (not_not.mpr hy) _
  have hbD (y) : ‖D y‖ ≤ (L+1)/r^n := by
    by_cases hy : y ∈ Sᶜ
    · rw [show D y = localKernel k x r y from Set.indicator_of_mem hy _]
      exact localKernel_bound hr (fun z => (hL z).trans (by linarith)) x y
    · rw [show D y = 0 from Set.indicator_of_notMem hy _,norm_zero]
      positivity
  have htD : |(∫ y in E, D y) - (∫ y in H, D y)| ≤ ε/4 :=
    h D hdD (hri.indicator hS.compl) hsD hzD hbD
  have ht' : (∫ y in H, localKernel k x r y) = 1/2 := localKernel_tangent hr hw hi heven hm x
  rw [Real.dist_eq,← ht']
  dsimp only [D] at htD
  apply abs_lt.mpr
  constructor <;> linarith only [abs_le.mp htD,abs_le.mp htE,abs_le.mp htH,ha,hε]

end Crossing.Contact
end
