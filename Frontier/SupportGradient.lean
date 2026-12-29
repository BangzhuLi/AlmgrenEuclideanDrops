module

public import Frontier.RollingNormal

@[expose] public section

/-! Lipschitz selections of supporting slopes on an open set. This also
works when support is only known for pairs of points in that set. -/
open Set Filter Metric
open scoped Topology ContDiff
noncomputable section
namespace Crossing.Contact
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    {s : Set X} {f : X → ℝ} {V : X → X} {L : ℝ}

theorem smooth_of_lipschitz_support (hs : IsOpen s) (hL : 0 ≤ L)
    (hsup : ∀ x ∈ s, ∀ y ∈ s, inner ℝ (V x) (y-x) ≤ f y - f x)
    (hlip : ∀ x ∈ s, ∀ y ∈ s, ‖V x - V y‖ ≤ L * ‖x-y‖) :
    (∀ x ∈ s, HasGradientAt f (V x) x) ∧
    ContDiffOn ℝ 1 f s ∧
    ∀ x ∈ s, ∀ y ∈ s, ‖f y - f x - inner ℝ (V x) (y-x)‖ ≤ L * ‖y-x‖^2 := by
  have hb : ∀ x ∈ s, ∀ y ∈ s,
      ‖f y - f x - inner ℝ (V x) (y-x)‖ ≤ L * ‖y-x‖^2 := by
    intro x hx y hy
    rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr (hsup x hx y hy))]
    have hu := hsup y hy x hx
    rw [← neg_sub y x,inner_neg_right] at hu
    have hu' : f y - f x - inner ℝ (V x) (y-x) ≤ inner ℝ (V y - V x) (y-x) := by
      rw [inner_sub_left]
      linarith
    refine hu'.trans ((real_inner_le_norm _ _).trans ?_)
    rw [sq,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hlip y hy x hx) (norm_nonneg _)
  have hd : ∀ x ∈ s, HasGradientAt f (V x) x := by
    intro x hx
    rw [hasGradientAt_iff_hasFDerivAt,hasFDerivAt_iff_isLittleO]
    refine Asymptotics.IsLittleO.of_bound ?_
    intro ε hε
    have he : ∀ᶠ y in 𝓝 x, L * ‖y-x‖ < ε := by
      have hc : ContinuousAt (fun y => L * ‖y-x‖) x := by fun_prop
      exact hc.eventually (gt_mem_nhds (by simpa using hε))
    filter_upwards [he,hs.mem_nhds hx] with y hy hys
    refine (hb x hx y hys).trans ?_
    rw [sq,← mul_assoc]
    exact mul_le_mul_of_nonneg_right hy.le (norm_nonneg _)
  refine ⟨hd,?_,hb⟩
  have hv : LipschitzOnWith (Real.toNNReal L) V s := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    rw [dist_eq_norm,dist_eq_norm,Real.coe_toNNReal _ hL]
    exact hlip x hx y hy
  rw [show (1 : WithTop ℕ∞) = 0 + 1 by simp, contDiffOn_succ_iff_fderiv_of_isOpen hs]
  refine ⟨fun x hx => (hd x hx).hasFDerivAt.differentiableAt.differentiableWithinAt,by simp,?_⟩
  rw [contDiffOn_zero]
  exact ((InnerProductSpace.toDual ℝ X).continuous.comp_continuousOn hv.continuousOn).congr
    (fun x hx => (hd x hx).hasFDerivAt.fderiv)

end Crossing.Contact
end
