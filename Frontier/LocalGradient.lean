module

public import Frontier.GradientSequence
public import Frontier.BregmanAE
public import Frontier.InverseIntegral

@[expose] public section

/-! Retaining local slope bounds while approximating inverse gradients. -/
open Set Filter MeasureTheory Metric LiMath.Analysis
open MeasureTheory.Measure
open scoped Topology ContDiff NNReal ENNReal Pointwise
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K : Set (Model.X n)} {p u x : Model.X n} {r t b : ℝ}
variable {g : Model.X n → ℝ} {v a : ℝ}

variable {E A D : Set (Model.X n)} {y : Model.X n} {ε d B τ : ℝ}
open Crossing.Jacobian Crossing.Alex

theorem gradient_norm_of_subgradient_bound (hg : ConvexOn ℝ univ g) (hb : 0 ≤ B)
    (hu : ∀ w : Model.X n, (∀ z, g x + inner ℝ w (z-x) ≤ g z) → ‖w‖ ≤ B) :
    ‖gradient g x‖ ≤ B := by
  by_cases hd : DifferentiableAt ℝ g x
  · exact hu _ (fun z =>
      OAI.WeakMTWTransport.ConvexProximal.gradient_subgradient hg hd.hasFDerivAt z (mem_univ _))
  · unfold gradient
    rw [fderiv_zero_of_not_differentiableAt hd,map_zero,norm_zero]
    exact hb

theorem moll_norm_on_half_ball {k : Model.X n → ℝ} {f : Model.X n → Model.X n}
    (hk : Continuous k) (hs : Function.support k ⊆ ball 0 1)
    (hpos : ∀ z, 0 ≤ k z) (hm : ∫ z, k z = 1) (hr : 0 < r) (hrd : r ≤ d / 2)
    (hf : ∀ z ∈ ball y d, ‖f z‖ ≤ B) (hx : x ∈ ball y (d/2)) :
    ‖moll volume k f r x‖ ≤ B := by
  have hc : HasCompactSupport k := HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall 0 1) (hs.trans ball_subset_closedBall)
  have hi := hk.integrable_of_hasCompactSupport (μ := volume) hc
  refine le_trans (b := ∫ z, k z * B) ?_ (by rw [integral_mul_const,hm,one_mul])
  apply norm_integral_le_of_norm_le (hi.mul_const B)
  refine Eventually.of_forall fun z => ?_
  by_cases hz : k z = 0
  · simp [hz]
  rw [norm_smul,Real.norm_of_nonneg (hpos z)]
  apply mul_le_mul_of_nonneg_left _ (hpos z)
  apply hf
  have hz' : ‖z‖ < 1 := by simpa [mem_ball] using hs (show z ∈ Function.support k from hz)
  have he : dist (x - r • z) x ≤ d / 2 := by
    rw [dist_eq_norm, sub_right_comm,sub_self,zero_sub,norm_neg,norm_smul_of_nonneg hr.le]
    exact (mul_le_of_le_one_right hr.le hz'.le).trans hrd
  rw [mem_ball]
  linarith only [he, mem_ball.mp hx,dist_triangle (x-r • z) x y]

/-- The approximating functions are selected independently of the Hessian representative. -/
theorem local_gradient_sequence {L : ℝ≥0} (hc : ConvexOn ℝ univ g)
    (hf : LipschitzWith L g) (hd : 0 < d)
    (hb : ∀ z ∈ ball y d, ‖gradient g z‖ ≤ B) :
    ∃ u, GradientSequence g L u ∧ ∀ j, ∀ z ∈ ball y (d/2), ‖gradient (u j) z‖ ≤ B := by
  obtain ⟨k,hk,hs,hpos,hm⟩ := exists_unit_kernel (volume : Measure (Model.X n))
  let r := fun j : ℕ => min (d/2) (1/((j:ℝ)+1))
  have hr (j : ℕ) : 0 < r j := by unfold r; positivity
  have hrt : Tendsto r atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall hr⟩
    simpa only [min_eq_right (half_pos hd).le] using
      (tendsto_const_nhds (x := d/2)).min tendsto_one_div_add_atTop_nhds_zero_nat
  let u := fun j => potentialMoll volume k g (r j)
  have hu j := smooth_potential_moll hf hc hk hs hpos hm (hr j)
  have he (j : ℕ) : gradient (u j) = moll volume k (gradient g) (r j) := (hu j).2.2.2
  refine ⟨u,⟨fun j => ⟨(hu j).1,(hu j).2.1,(hu j).2.2.1⟩,?_⟩,?_⟩
  · intro x D hh
    have ha : ∀ᵐ z ∂volume, z ∈ {z | DifferentiableAt ℝ g z} := hf.ae_differentiableAt
    obtain ⟨hv,hdv⟩ := moll_tendsto_within (gradient_measurable g)
      (gradient_norm_le_lip hf) ha hh.2.1 hk hs hpos hm
    simp only [he]
    exact ⟨hv.comp hrt,hdv.comp hrt⟩
  · intro j z hz
    rw [he]
    exact moll_norm_on_half_ball hk.continuous hs hpos hm (hr j) (min_le_left _ _) hb hz


end Crossing.Contact
end
