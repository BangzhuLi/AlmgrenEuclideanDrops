import Frontier.HalfTest
import Frontier.TestTilt
import Frontier.GoodCylinder
import Frontier.CylinderNormalFlux

/-! Flux in a shrinking cylinder centered at a reduced point. Both the
normal error and the half-space discrepancy are little-o of r^(n-1). -/
open Set Filter Metric MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {E : Set (Model.X n)} {x v : Model.X n} {ε : ℝ}

set_option maxHeartbeats 650000 in
theorem GoodCylinder.deriv_control {hv : ‖v‖ = 1} {f : tangentSpace v → ℝ} {ψ : ℝ → ℝ}
    (g : GoodCylinder hv f ψ) :
    ∃ δ L : ℝ, 0 < δ ∧ δ ≤ 1 ∧ 0 < L ∧
    ∀ (x : Model.X n) {r : ℝ}, 0 < r →
      let D := fun y => fderiv ℝ (cylinderCutoff hv x r f ψ) y v
      Measurable D ∧ Integrable D volume ∧ Function.support D ⊆ ball x (6*r) ∧
      (∀ y, |inner ℝ v (y-x)| < δ*r → D y = 0) ∧ (∀ y, ‖D y‖ ≤ L/r) := by
  obtain ⟨η,hη,h⟩ := g.one
  obtain ⟨M,hM⟩ := g.hψc.deriv.exists_bound_of_continuous g.hψ.continuous_deriv_one
  refine ⟨min η 1,max M 1,lt_min hη one_pos,min_le_right _ _,zero_lt_one.trans_le
    (le_max_right _ _),?_⟩
  intro x r hr D
  have hc := cylinderCutoff_compact hv x hr.ne' g.hfc g.hψc
  have hd := cylinderCutoff_contDiff hv x r g.hf g.hψ
  have hi : Continuous D := (hd.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hk : HasCompactSupport D := by
    change HasCompactSupport ((fun A : Model.X n →L[ℝ] ℝ => A v) ∘
      fderiv ℝ (cylinderCutoff hv x r f ψ))
    exact (hc.fderiv ℝ).comp_left rfl
  refine ⟨hi.measurable,hi.integrable_of_hasCompactSupport hk,?_,?_,?_⟩
  · intro y hy
    have ht : y ∈ tsupport (cylinderCutoff hv x r f ψ) := by
      by_contra hu
      exact hy (by unfold D;rw [fderiv_of_notMem_tsupport ℝ hu];rfl)
    have hh : y ∈ closedBall x (4*r) := closure_minimal
      ((g.support x hr).trans ball_subset_closedBall) isClosed_closedBall ht
    exact mem_ball.mpr (by linarith [mem_closedBall.mp hh])
  · intro y hy
    let t := r⁻¹ * inner ℝ v (y-x)
    have ht : |t| < η := by
      unfold t
      rw [abs_mul,abs_inv,abs_of_pos hr,inv_mul_lt_iff₀ hr,mul_comm r]
      exact hy.trans_le (mul_le_mul_of_nonneg_right (min_le_left _ _) hr.le)
    have hd' : ψ =ᶠ[𝓝 t] fun _ => (1:ℝ) := by
      filter_upwards [continuous_abs.continuousAt (gt_mem_nhds ht)] with s hs
      exact h s (le_of_lt hs)
    unfold D
    rw [cylinderCutoff_fderiv_normal hv x r g.hf g.hψ,hd'.deriv_eq,deriv_const,mul_zero,mul_zero]
  · intro y
    unfold D
    rw [cylinderCutoff_fderiv_normal hv x r g.hf g.hψ,norm_mul,norm_mul,
      Real.norm_eq_abs,abs_inv,abs_of_pos hr,div_eq_inv_mul]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [Real.norm_eq_abs,abs_of_nonneg (g.fb _).1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (g.fb _).2).trans
      ((hM _).trans (le_max_left _ _))

theorem reduced_cylinder_limit (hn : 1 ≤ n) (he : Model.finitePerimeter E)
    (hv : volume E ≠ ⊤) (hx : x ∈ reducedBoundary E)
    {hu : ‖outerNormal E x‖ = 1} {f : tangentSpace (outerNormal E x) → ℝ}
    {ψ : ℝ → ℝ} (g : GoodCylinder hu f ψ) :
    Tendsto (fun r : ℝ =>
      (∫ y, cylinderCutoff hu x r f ψ y ∂perimeterMeasure E) / r^(n-1))
      (𝓝[>] 0) (𝓝 (∫ z, f z)) := by
  obtain ⟨δ,L,hd,hd',hL,h⟩ := g.deriv_control
  have hz : ψ 0 = 1 := g.ψ_one.self_of_nhds
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  have he' : 0 < ε/3 := by positivity
  filter_upwards [self_mem_nhdsWithin, reduced_test_tilt hn he hv hx he',
    reduced_plateau_test hn he hv hx hd hd' hL he'] with r hr ht hp
  change 0 < r at hr
  obtain ⟨hm,hi,hs,ho,hb⟩ := h x hr
  have h₁ := ht _ (cylinderCutoff_contDiff hu x r g.hf g.hψ)
    (cylinderCutoff_compact hu x hr.ne' g.hfc g.hψc) (g.range x r) (g.support x hr)
  have h₂ := hp _ hm hi hs ho hb
  rw [cylinderCutoff_integral_normal hu x hr g.hf g.hψ g.hψc hz] at h₂
  rw [Real.dist_eq,div_sub' (pow_ne_zero _ hr.ne'),abs_div,
    abs_of_pos (pow_pos hr _),div_lt_iff₀ (pow_pos hr _)]
  rw [abs_le] at h₁ h₂
  rw [abs_lt]
  constructor <;> linarith [mul_pos hε (pow_pos hr (n-1))]

end Crossing.Contact
end
