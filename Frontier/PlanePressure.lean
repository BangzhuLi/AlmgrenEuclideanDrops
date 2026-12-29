module

public import Frontier.PlaneLipschitz

@[expose] public section
open Set Filter Metric MeasureTheory MeasureTheory.Measure LiMath.Analysis
open scoped Topology NNReal ContDiff Interval
noncomputable section
namespace Crossing.Contact

open Crossing.Jacobian

variable {K : Set (Model.X 2)} {p u : Model.X 2} {r v : ℝ} {g : Model.X 2 → ℝ}

theorem tangentHeight_support {n : ℕ} {K : Set (Model.X n)} {p u : Model.X n}
    (hk : Model.body K) (hr : 0 < r) (hs : InnerSpheres K r) (hp : Outer K p u) :
    let U := tangentHeight K p u
    let D := ball (0 : tangentSpace u) (r/4)
    ∀ x ∈ D, ∀ y ∈ D, U x + inner ℝ (gradient U x) (y-x) ≤ U y := by
  intro U D x hx y hy
  obtain ⟨V,_,hsub,_,hl⟩ := fibre_slopes hk hs hp hr
  obtain ⟨hg,_,_⟩ := smooth_of_lipschitz_support isOpen_ball (by positivity : 0 ≤ 18/r) hsub hl
  have h := hsub _ (tangentHeight_base_mem p hx) _ (tangentHeight_base_mem p hy)
  rw [← (hg _ (tangentHeight_base_mem p hx)).gradient, add_sub_add_left_eq_sub] at h
  unfold U
  rw [(tangentHeight_hasGradient hk hr hs hp hx).gradient, Submodule.coe_inner]
  change tangentHeight K p u x +
      inner ℝ (P u (gradient (fibreLevel K u) (p + (x : Model.X n))))
        ((y : Model.X n) - (x : Model.X n)) ≤ tangentHeight K p u y
  rw [P_apply,inner_sub_left, real_inner_smul_left,inner_sub_right u, (show inner ℝ u (y : Model.X n) = 0 from y.2),
    (show inner ℝ u (x : Model.X n) = 0 from x.2),sub_zero,
    mul_zero,sub_zero]
  exact (le_sub_iff_add_le'.mp h)

theorem plane_pressure_nonnegative (hv : 0 < v) (hg : Model.potential g)
    (hm : Model.convexMin g v K) (hr : 0 < r) (hs : InnerSpheres K r)
    (hp : Outer K p u) {w : tangentSpace u} (hw : w ∈ ball 0 (r/4)) :
    0 ≤ surfacePressure K g - g (chartSurface K p u w) := by
  let a := lineIsometry (show Module.finrank ℝ (tangentSpace u) = 1 from tangentSpace_dim hp.2.1)
  have h := slope_deriv_nonneg (tangentHeight_support hm.1 hr hs hp)
    (show w ∈ interior (ball 0 (r/4)) by rwa [isOpen_ball.interior_eq])
    (plane_graph_hasFDerivAt hv hg hm hr hs hp hw).hasFDerivWithinAt (a 1)
  rw [_root_.smul_apply, ContinuousLinearMap.id_apply,real_inner_smul_left,real_inner_self_eq_norm_sq,
    a.norm_map,norm_one,one_pow,mul_one] at h
  unfold planeGraphCurvature at h
  exact nonneg_of_mul_nonneg_right h (by positivity)

/-- A possible zero-pressure point gives a bound in terms of the two
heights at opposite arguments. Convexity of g is used at the midpoint. -/
theorem plane_zero_pressure_bound (hv : 0 < v) (hg : Model.potential g)
    (hm : Model.convexMin g v K) (hr : 0 < r) (hs : InnerSpheres K r)
    (hp : Outer K p u) (hz : g p = surfacePressure K g) :
    ∃ C : ℝ, 0 < C ∧ ∀ w ∈ ball (0 : tangentSpace u) (r/4),
      ‖fderiv ℝ (gradient (tangentHeight K p u)) w‖ ≤
        C * (|tangentHeight K p u w| + |tangentHeight K p u (-w)|) := by
  let U := tangentHeight K p u
  let Y := chartSurface K p u
  let D := ball (0 : tangentSpace u) (r/4)
  obtain ⟨L,hL⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (hm.1.1.union (isCompact_closedBall p (r/4))) hg.1.locallyLipschitz.locallyLipschitzOn
  have hnear (w : tangentSpace u) (hw : w ∈ D) :
      g (p + (w : Model.X 2)) ≤ g (Y w) + L * |U w| := by
    have h₁ : (Y w) ∈ K := hm.1.1.isClosed.frontier_subset
      ((chartSurface_local (by decide) hm.1 hs hp hr).1 w hw)
    have ht := hL.dist_le_mul _ (Or.inr (ball_subset_closedBall (tangentHeight_base_mem p hw)))
      _ (Or.inl h₁)
    rw [Real.dist_eq,dist_eq_norm,show p+(w : Model.X 2) - Y w = U w • u by
      unfold Y chartSurface U tangentHeight; abel,norm_smul,hp.2.1,mul_one,Real.norm_eq_abs] at ht
    linarith only [(le_abs_self _).trans ht]
  refine ⟨8*((L : ℝ)+1),by positivity,?_⟩
  intro w hw
  have hw' : -w ∈ D := by simpa [D,mem_ball] using hw
  have hn := plane_pressure_nonnegative hv hg hm hr hs hp hw
  have hn' := plane_pressure_nonnegative hv hg hm hr hs hp hw'
  have hmid := hg.1.2 (mem_univ (p + (w : Model.X 2)))
    (mem_univ (p + ((-w : tangentSpace u) : Model.X 2)))
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  rw [show (1/2:ℝ) • (p + (w : Model.X 2)) + (1/2:ℝ) •
      (p + ((-w : tangentSpace u) : Model.X 2)) = p by rw [Submodule.coe_neg]; module,
    smul_eq_mul,smul_eq_mul,hz] at hmid
  have hb : surfacePressure K g - g (Y w) ≤
      ((L:ℝ)+1)*(|U w|+|U (-w)|) := by
    change 0 ≤ surfacePressure K g - g (Y (-w)) at hn'
    linarith only [hmid,hnear w hw,hnear (-w) hw',hn',abs_nonneg (U w),abs_nonneg (U (-w))]
  have hq := (tangentHeight_normal (by decide : 1 ≤ 2) hm.1 hr hs hp hw).1
  have h8 : (Real.sqrt (1+‖gradient U w‖^2))^3 ≤ 8 := by
    have hh : Real.sqrt (1+‖gradient U w‖^2) ≤ 2 :=
      (Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num; exact hq⟩)
    exact (pow_le_pow_left₀ (by positivity) hh 3).trans_eq (by norm_num)
  rw [(plane_graph_hasFDerivAt hv hg hm hr hs hp hw).fderiv]
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro y
  rw [_root_.smul_apply,ContinuousLinearMap.id_apply,norm_smul,Real.norm_eq_abs]
  unfold planeGraphCurvature
  rw [abs_of_nonneg (mul_nonneg (by positivity) hn)]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  rw [mul_assoc (8 : ℝ)]
  exact mul_le_mul h8 hb hn (by norm_num)

end Crossing.Contact
end
