module

public import Frontier.GraphInterior
public import Frontier.ChordBall
public import Frontier.Slopes
public import Frontier.AmbientShape
public import Frontier.SurfaceRademacher

@[expose] public section

/-! Uniform quadratic support of the body implies a lower bound for
every classical tangent Hessian. -/
open Set Filter Metric MeasureTheory LiMath.Analysis
open scoped Topology ContDiff
noncomputable section
namespace Crossing.Contact

variable {n : ℕ} {K : Set (Model.X n)} {g : Model.X n → ℝ} {v r c : ℝ} {p u : Model.X n}

theorem tangentHeight_strong_support (hn : 1 ≤ n) (hk : Model.body K)
    (hr : 0 < r) (hi : InnerSpheres K r) (hp : Outer K p u)
    (hc : 0 < c) (hq : QuadraticSupport K c) :
    let U := tangentHeight K p u
    let D := ball (0 : tangentSpace u) (r/4)
    ∀ x ∈ D, ∀ y ∈ D,
      U x + inner ℝ (gradient U x) (y-x) + c*‖y-x‖^2 ≤ U y := by
  intro U D x hx y hy
  let S := chartSurface K p u
  let q := gradient U x
  let N := gradient (signedSupport K) (S x)
  have hN : Outer K (S x) N := by
    have ho := ((rolling_chart hk hi hp hr).2.2.2.2.1 _
      (tangentHeight_base_mem p hx)).2.2.2.2.2.2
    unfold N S chartSurface
    rw [signedSupport_gradient_outer hn hk hr hi ho]
    exact ho
  have hyK : S y ∈ K := hk.1.isClosed.frontier_subset
    ((chartSurface_local hn hk hi hp hr).1 y hy)
  have hbound : ‖y-x‖^2 ≤ ‖S y - S x‖^2 := by
    have hxy : chartCoordinate hp.2.1 (S y - S x) = y - x := by
      rw [show S y - S x = (S y - p) - (S x - p) by abel,map_sub,
        chartCoordinate_surface hp,chartCoordinate_surface hp]
    rw [← hxy]
    exact P_contract_sq hp.2.1 _
  let W := Real.sqrt (1 + ‖q‖^2)
  have hW : 1 ≤ W := Real.one_le_sqrt.mpr (by linarith only [sq_nonneg ‖q‖])
  have he : inner ℝ (u + (q : Model.X n)) (S x - S y) =
      U y - U x - inner ℝ q (y-x) := by
    have hs (z : tangentSpace u) : S z = p + (z : Model.X n) - U z • u := rfl
    have hqu : inner ℝ (q : Model.X n) u = 0 := (real_inner_comm _ _).trans q.2
    rw [hs,hs,inner_add_left,Submodule.coe_inner]
    simp only [inner_sub_right,inner_add_right,real_inner_smul_right,
      real_inner_self_eq_norm_sq,hp.2.1,
      show inner ℝ u (x : Model.X n) = 0 from x.2,
      show inner ℝ u (y : Model.X n) = 0 from y.2,hqu,Submodule.coe_sub]
    ring
  have hq' := hq _ _ hN _ hyK
  rw [show N = W⁻¹ • (u + (q : Model.X n)) from (tangentHeight_normal hn hk hr hi hp hx).2.1,
    real_inner_smul_left,he] at hq'
  have hh : W⁻¹ * (c*‖y-x‖^2) ≤ W⁻¹ * (U y - U x - inner ℝ q (y-x)) :=
    (mul_le_of_le_one_left (by positivity : 0 ≤ c*‖y-x‖^2)
      (inv_le_one_of_one_le₀ hW)).trans ((mul_le_mul_of_nonneg_left hbound hc.le).trans hq')
  have h' := le_of_mul_le_mul_left hh (inv_pos.mpr (zero_lt_one.trans_le hW))
  change U x + inner ℝ q (y-x) + c*‖y-x‖^2 ≤ U y
  linarith only [h']

private theorem strong_slope_bound {T : Type*} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    {U : T → ℝ} {V : T → T} {D : Set T} {w : T}
    (hs : ∀ x ∈ D, ∀ y ∈ D,
      U x + inner ℝ (V x) (y-x) + c*‖y-x‖^2 ≤ U y)
    (hw : w ∈ interior D) (hd : DifferentiableAt ℝ V w) (z : T) :
    2*c*‖z‖^2 ≤ inner ℝ (fderiv ℝ V w z) z := by
  let f := fun x => U x - c*‖x‖^2
  let A : T →L[ℝ] T := (2*c) • ContinuousLinearMap.id ℝ T
  have h (x) (hx : x ∈ D) (y) (hy : y ∈ D) :
      f x + inner ℝ (V x - A x) (y-x) ≤ f y := by
    have h' := hs x hx y hy
    rw [norm_sub_sq_real,real_inner_comm x y] at h'
    unfold f
    rw [inner_sub_left,show A x = (2*c) • x from rfl,real_inner_smul_left,
      inner_sub_right x,real_inner_self_eq_norm_sq]
    linarith only [h']
  have h' := Crossing.Jacobian.slope_deriv_nonneg (z := fun y => V y - A y)
    h hw (hd.hasFDerivAt.sub A.hasFDerivAt).hasFDerivWithinAt z
  change 0 ≤ inner ℝ (fderiv ℝ V w z - (2*c) • z) z at h'
  rw [inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq] at h'
  exact sub_nonneg.mp h'

theorem convex_min_graph_hessian_lower (hn : 1 ≤ n) (hv : 0 < v)
    (hg : Model.potential g) (hm : Model.convexMin g v K)
    (hr : 0 < r) (hi : InnerSpheres K r) (hp : Outer K p u)
    (hc : 0 < c) (hq : QuadraticSupport K c)
    {w : tangentSpace u} (hw : w ∈ ball 0 (r/4)) (z : tangentSpace u) :
    2*c*‖z‖^2 ≤ inner ℝ (fderiv ℝ (gradient (tangentHeight K p u)) w z) z := by
  apply strong_slope_bound (tangentHeight_strong_support hn hm.1 hr hi hp hc hq)
    (show w ∈ interior (ball 0 (r/4)) by rwa [isOpen_ball.interior_eq]) _ z
  exact ((convex_min_graph_gradient_C1 hn hv hg hm hr hi hp).differentiableOn
    one_ne_zero).differentiableAt (isOpen_ball.mem_nhds hw)

end Crossing.Contact
end
