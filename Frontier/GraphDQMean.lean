module

public import Frontier.GraphQuotient
public import Frontier.AffineSix
public import Frontier.GraphPDE

@[expose] public section

/-! Interior differentiability of the directional derivatives of a C¹ field.
A single frozen frame is used at both centers. -/
open Set Metric MeasureTheory LiMath.Analysis Filter
open scoped Topology NNReal ContDiff
noncomputable section
namespace Crossing.Contact

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X]
  {D : Set X} {y x e : X} {M t : ℝ} {V : X → X} {f : X → ℝ}
  {A : X → ((X →L[ℝ] X) →L[ℝ] ℝ)} {R : X →L[ℝ] X}

variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [μ.IsAddHaarMeasure]
  {b : X → ℝ} {U : X → X} {L : ℝ≥0}

theorem graphDQ_mean (hV : GraphJet V D M) (hA : GraphJet A D M)
    (hf : GraphJet f D M) (hM : 0 ≤ M) (he : ‖e‖ ≤ 1)
    (hp : GraphPDE A V f D) (hb : RadialUnit μ b)
    (ht : 0 < t) (ht1 : t < 1) (hi : closedBall x (3*t^4) ⊆ D)
    (hR : GraphFrameAt (A x) R) (hU : LipschitzWith L U)
    (hext : EqOn (graphDQ V e t) U (closedBall x (2*t^4))) (hy : ‖y-x‖ ≤ t^6) :
    ‖frozenMean μ b R U (t^4) y - fderiv ℝ V y e‖ ≤
      (2*(2*M+5*M^2)+M)*t^7 := by
  have hpos : 0 < t^4 := by positivity
  have h6 : t^6 < t^4 := by
    have h2 : t^2 < 1 := by nlinarith only [ht,ht1]
    nlinarith only [mul_lt_mul_of_pos_left h2 hpos]
  have hy' : y ∈ closedBall x (2*t^4) := by
    rw [mem_closedBall,dist_eq_norm]
    linarith only [hy,h6,hpos]
  have hQ := graphDQ_approx hV hM he ht ht1.le (graphDQ_local ht ht1.le hi hy')
  rw [hext hy'] at hQ
  have hs : ∀ᵐ z ∂μ, z ∈ closedBall y (‖R‖ * t^4) →
      (fderiv ℝ U z).toLinearMap.IsSymmetric ∧
      |traceDiv ((R.comp R) ∘ U) z - linearGraphRhs A V f e x| ≤ (2*M+5*M^2)*t^3 := by
    filter_upwards with z
    intro hz
    have hz' : z ∈ ball x (2*t^4) := by
      rw [mem_ball]
      refine (dist_triangle z y x).trans_lt ?_
      rw [← dist_eq_norm] at hy
      have hR' := (mem_closedBall.mp hz).trans (mul_le_of_le_one_left hpos.le hR.bound)
      linarith only [hR',hy,h6]
    have hE : graphDQ V e t =ᶠ[𝓝 z] U := by
      filter_upwards [isOpen_ball.mem_nhds hz'] with w hw
      exact hext (ball_subset_closedBall hw)
    have hz₂ := ball_subset_closedBall hz'
    have hh := graphDQ_local ht ht1.le hi hz₂
    have h₀ := hh (mem_closedBall_self (by positivity))
    have h₁ := hh (graphDQ_shift he t z)
    have hD := graphDQ_hasFDerivAt hV h₀ h₁
    constructor
    · rw [← hE.fderiv_eq,hD.fderiv]
      exact LinearMap.IsSymmetric.smul (by simp)
        ((hp.symm _ h₁).sub (hp.symm _ h₀))
    · have hd : DifferentiableAt ℝ U z := hD.differentiableAt.congr_of_eventuallyEq hE.symm
      rw [traceDiv,fderiv_comp z (R.comp R).differentiableAt hd,(R.comp R).fderiv,
        ← hE.fderiv_eq,hR.tr]
      exact graphDQ_error hV hA hf hM he hp.equation ht ht1.le hi hz₂
  have hJ := frozen_mean_error hU hb hR.symm hR.det rfl (by positivity) y hpos hs
  exact (norm_sub_le_norm_sub_add_norm_sub _ (U y) _).trans
    ((add_le_add ((hR.elliptic _).trans (mul_le_mul_of_nonneg_left hJ (by norm_num)))
      hQ).trans_eq (by ring))

def graphDQCost (μ : Measure X) (b : X → ℝ) (M : ℝ) :=
  2*(2*(2*M+5*M^2)+M)+4 * radialKernelCost μ b * (lipschitzExtensionConstant X : ℝ) * M

theorem graphDQ_affine (hV : GraphJet V D M) (hA : GraphJet A D M)
    (hf : GraphJet f D M) (hM : 0 ≤ M) (he : ‖e‖ ≤ 1)
    (hp : GraphPDE A V f D) (hb : RadialUnit μ b)
    (ht : 0 < t) (ht1 : t < 1) (hi : closedBall x (3*t^4) ⊆ D) :
    ∃ P, AffineAtScale6 (fun y => fderiv ℝ V y e) x P (graphDQCost μ b M) t := by
  obtain ⟨R,hR⟩ := hp.frames _ (hi (mem_closedBall_self (by positivity)))
  obtain ⟨U,hU,hE⟩ := (graphDQ_lipschitz hV he ht ht1.le hi).extend_finite_dimension
  have h4 : 0 < t^4 := by positivity
  obtain ⟨P,hP⟩ := frozen_taylor hU hb hR.det hR.bound hR.elliptic x h4
  have h₀ := graphDQ_mean hV hA hf hM he hp hb ht ht1 hi hR hU hE
    (y := x) (by rw [sub_self,norm_zero]; positivity)
  refine ⟨P,fun w hw => ?_⟩
  let F := frozenMean μ b R U (t^4)
  have h₁ := graphDQ_mean hV hA hf hM he hp hb ht ht1 hi hR hU hE
    (y := x+w) (by rwa [add_sub_cancel_left])
  rw [norm_sub_rev] at h₁
  have h₂ : ‖F (x+w) - F x - P w‖ ≤
      4 * radialKernelCost μ b * (lipschitzExtensionConstant X : ℝ) * M * t^7 := by
    have hdiv : 2 * ‖w‖ / t^4 ≤ 2*t^2 := by
      rw [div_le_iff₀ h4]
      linarith only [hw]
    have hcost := radialKernelCost_nonneg μ b
    have hT := hP w
    rw [NNReal.coe_mul,Real.coe_toNNReal _ (by positivity)] at hT
    refine hT.trans ?_
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hdiv 2)
      (by positivity : 0 ≤ radialKernelCost μ b *
        ((lipschitzExtensionConstant X : ℝ) * (M/t) * t^4))).trans_eq ?_
    field_simp
    ring
  change ‖fderiv ℝ V (x+w) e - fderiv ℝ V x e - P w‖ ≤ _
  rw [show fderiv ℝ V (x+w) e - fderiv ℝ V x e - P w =
    (fderiv ℝ V (x+w) e - F (x+w)) + (F x - fderiv ℝ V x e) +
    (F (x+w) - F x - P w) by abel]
  exact (norm_add_le _ _).trans ((add_le_add
    ((norm_add_le _ _).trans (add_le_add h₁ h₀)) h₂).trans_eq (by unfold graphDQCost; ring))

theorem graphDQ_contDiff {s r : ℝ} (hV : GraphJet V (ball 0 r) M)
    (hA : GraphJet A (ball 0 r) M) (hf : GraphJet f (ball 0 r) M) (hM : 0 ≤ M)
    (he : ‖e‖ ≤ 1) (hp : GraphPDE A V f (ball 0 r)) (hb : RadialUnit μ b)
    (hs : s < r) : ContDiffOn ℝ 1 (fun y => fderiv ℝ V y e) (ball 0 s) := by
  have hr : 0 < r-s := sub_pos.mpr hs
  have hcost := radialKernelCost_nonneg μ b
  refine contDiffOn_of_affine6_scales isOpen_ball
    (show 0 < min (1/2) ((r-s)/3) by positivity)
    (show 0 ≤ graphDQCost μ b M by unfold graphDQCost; positivity) ?_
  intro x hx t ht ht'
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp ht'
  have ht1 : t < 1 := by linarith only [h₁]
  apply graphDQ_affine hV hA hf hM he hp hb ht ht1
  intro z hz
  rw [mem_ball] at hx ⊢
  rw [mem_closedBall] at hz
  have ht4 : t^4 ≤ t := pow_le_of_le_one ht.le ht1.le (by decide)
  exact (dist_triangle z x 0).trans_lt (by linarith only [hz,hx,ht4,h₂])

end Crossing.Contact
end
