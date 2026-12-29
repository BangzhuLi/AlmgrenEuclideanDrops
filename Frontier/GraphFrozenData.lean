module

public import Frontier.GraphFrozen
public import Frontier.GraphFrame
public import Frontier.FrozenLocal
public import Frontier.Symmetry

@[expose] public section

/-! A frozen radial mean estimate on actual tangent graphs.
Symmetry is obtained by differentiating their gradient fields. -/
open Set Filter Metric MeasureTheory LiMath.Analysis
open scoped Topology NNReal ContDiff
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian

section Normalized
variable {T : Type*} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
  {V : T → T} {y : T}

theorem graph_frozen_div (hd : DifferentiableAt ℝ V y) (z : T) :
    traceDiv (Jacobian.bend z ∘ V) y =
      W z * traceDiv (fderiv ℝ graphSlopeFlux z ∘ V) y := by
  rw [traceDiv,traceDiv,fderiv_comp y (Jacobian.bend z).differentiableAt hd,
    fderiv_comp y (fderiv ℝ graphSlopeFlux z).differentiableAt hd,
    (Jacobian.bend z).fderiv,(fderiv ℝ graphSlopeFlux z).fderiv]
  change _ = W z * LinearMap.trace ℝ T
    ((fderiv ℝ normal z).comp (fderiv ℝ V y)).toLinearMap
  rw [(normal_deriv z).fderiv]
  change _ = W z * LinearMap.trace ℝ T
    ((W z)⁻¹ • ((Jacobian.bend z).comp (fderiv ℝ V y)).toLinearMap)
  rw [map_smul,smul_eq_mul,mul_inv_cancel_left₀ (W_pos z).ne']

end Normalized

variable {n : ℕ} {K : Set (Model.X n)} {g : Model.X n → ℝ} {r v : ℝ}

/-- One choice of radius and error constant for all contact points,
normals and freezing centers. -/
theorem convex_min_graph_frozen_data_of_radius (hn : 1 ≤ n) (hv : 0 < v)
    (hg : Model.potential g) (hm : Model.convexMin g v K)
    (hr : 0 < r) (hs : InnerSpheres K r) :
    ∃ M : ℝ, 0 < M ∧ ∀ p u, Outer K p u →
      let V := gradient (tangentHeight K p u)
      let D := ball (0 : tangentSpace u) (r/4)
      LipschitzOnWith (Real.toNNReal (18/r)) V D ∧
      ∀ x ∈ D,
        let R := graphFlatten (V x)
        let A := Jacobian.bend (V x)
        let c := W (V x) * (surfacePressure K g - g (chartSurface K p u x))
        R.toLinearMap.IsSymmetric ∧ R.det ≠ 0 ∧ R.comp R = A ∧
        ‖R‖ ≤ 1 ∧ (∀ a, ‖a‖ ≤ 2 * ‖R a‖) ∧
        ∀ᵐ y ∂volume.restrict D, (fderiv ℝ V y).toLinearMap.IsSymmetric ∧
          |traceDiv (A ∘ V) y - c| ≤ M * ‖y-x‖ := by
  obtain ⟨B,hB,h⟩ := convex_min_graph_frozen_uniform_of_radius hn hv hg hm hr hs
  refine ⟨2*B,by positivity,?_⟩
  intro p u hp V D
  obtain ⟨hl,_,he⟩ := h p u hp
  refine ⟨hl,?_⟩
  intro x hx R A c
  have hz : 1 + ‖V x‖^2 ≤ 4 := (tangentHeight_normal hn hm.1 hr hs hp hx).1
  obtain ⟨hR,hD,hA,hN,hc⟩ := graphFlatten_data _ hz
  refine ⟨hR,hD,hA,hN,hc,?_⟩
  have hU := (tangentHeight_regular hm.1 hr hs hp).2.1
  have ho : IsOpen D := isOpen_ball
  have hne : (interior D).Nonempty := by rw [ho.interior_eq]; exact ⟨x,hx⟩
  have hgV (w : tangentSpace u) (hw : w ∈ interior D) :
      HasGradientAt (tangentHeight K p u) (V w) w :=
    ((hU.differentiableOn one_ne_zero).differentiableAt
      (ho.mem_nhds (interior_subset hw))).hasGradientAt
  filter_upwards [ae_restrict_mem measurableSet_ball,he] with y hy hfy
  have hd : DifferentiableAt ℝ V y := hfy.1
  constructor
  · exact symmetric_support_derivative (convex_ball 0 (r/4)) hne hgV hy
      hd.hasFDerivAt.hasFDerivWithinAt
  · have hW : W (V x) ≤ 2 := by nlinarith only [W_sq (V x),hz]
    unfold A c
    rw [graph_frozen_div hd,← mul_sub,abs_mul,abs_of_pos (W_pos _),
      show ∀ a b c : ℝ, a - (b-c) = a+c-b by intros; ring]
    exact (mul_le_mul_of_nonneg_left (hfy.2 x hx) (W_pos _).le).trans
      ((mul_le_mul_of_nonneg_right hW (by positivity : 0 ≤ B * ‖y-x‖)).trans_eq
        (mul_assoc _ _ _).symm)

theorem convex_min_graph_frozen_data (hn : 1 ≤ n) (hv : 0 < v)
    (hg : Model.potential g) (hm : Model.convexMin g v K) :
    ∃ r M : ℝ, 0 < r ∧ 0 < M ∧ InnerSpheres K r ∧ ∀ p u, Outer K p u →
      let V := gradient (tangentHeight K p u)
      let D := ball (0 : tangentSpace u) (r/4)
      LipschitzOnWith (Real.toNNReal (18/r)) V D ∧
      ∀ x ∈ D,
        let R := graphFlatten (V x)
        let A := Jacobian.bend (V x)
        let c := W (V x) * (surfacePressure K g - g (chartSurface K p u x))
        R.toLinearMap.IsSymmetric ∧ R.det ≠ 0 ∧ R.comp R = A ∧
        ‖R‖ ≤ 1 ∧ (∀ a, ‖a‖ ≤ 2 * ‖R a‖) ∧
        ∀ᵐ y ∂volume.restrict D, (fderiv ℝ V y).toLinearMap.IsSymmetric ∧
          |traceDiv (A ∘ V) y - c| ≤ M * ‖y-x‖ := by
  obtain ⟨r,hr,hs⟩ := convex_min_rolling hn hv hg hm
  obtain ⟨B,hB,h⟩ := convex_min_graph_frozen_data_of_radius hn hv hg hm hr hs
  exact ⟨r,B,hr,hB,hs,h⟩

/-- Interior quadratic approximation of the gradient in a frame frozen
at x. The averaging center y may be distinct. No regularity beyond that
of a convex-class minimizer is imposed. -/
theorem convex_min_graph_frozen_mean_of_radius (hn : 1 ≤ n) (hv : 0 < v)
    (hg : Model.potential g) (hm : Model.convexMin g v K)
    (hr : 0 < r) (hs : InnerSpheres K r) :
    ∃ B : ℝ, 0 < B ∧ ∀ p u, Outer K p u →
      let V := gradient (tangentHeight K p u)
      let D := ball (0 : tangentSpace u) (r/4)
      LipschitzOnWith (Real.toNNReal (18/r)) V D ∧
      ∃ b : tangentSpace u → ℝ, RadialUnit volume b ∧
        ∀ x ∈ D,
                 let R := graphFlatten (V x)
                 R.toLinearMap.IsSymmetric ∧ R.det ≠ 0 ∧ ‖R‖ ≤ 1 ∧
                 (∀ a, ‖a‖ ≤ 2 * ‖R a‖) ∧
                 ∀ y t, 0 < t → closedBall y t ⊆ D →
                   ‖frozenMean volume b R V t y - V y‖ ≤ B * (‖y-x‖ + t) * t := by
  obtain ⟨M,hM,h⟩ := convex_min_graph_frozen_data_of_radius hn hv hg hm hr hs
  refine ⟨2*M,by positivity,?_⟩
  intro p u hp V D
  obtain ⟨hl,hf⟩ := h p u hp
  obtain ⟨b,hb⟩ := exists_radial_unit (volume : Measure (tangentSpace u))
  refine ⟨hl,b,hb,?_⟩
  intro x hx R
  obtain ⟨hR,hD,hA,hN,hc,he⟩ := hf x hx
  refine ⟨hR,hD,hN,hc,?_⟩
  intro y t ht hi
  have hstep : ‖R‖ * t ≤ t := mul_le_of_le_one_left ht.le hN
  have hi' : closedBall y (‖R‖ * t) ⊆ D :=
    (closedBall_subset_closedBall hstep).trans hi
  refine (frozen_mean_error_bound hl isOpen_ball hb hR hD hA hM.le (by norm_num : (0:ℝ) ≤ 2)
    hc ht hi' he).trans ?_
  rw [← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (add_le_add_right hstep _) (by positivity)) ht.le

theorem convex_min_graph_frozen_mean (hn : 1 ≤ n) (hv : 0 < v)
    (hg : Model.potential g) (hm : Model.convexMin g v K) :
    ∃ r B : ℝ, 0 < r ∧ 0 < B ∧ InnerSpheres K r ∧ ∀ p u, Outer K p u →
      let V := gradient (tangentHeight K p u)
      let D := ball (0 : tangentSpace u) (r/4)
      LipschitzOnWith (Real.toNNReal (18/r)) V D ∧
      ∃ b : tangentSpace u → ℝ, RadialUnit volume b ∧
        ∀ x ∈ D,
                 let R := graphFlatten (V x)
                 R.toLinearMap.IsSymmetric ∧ R.det ≠ 0 ∧ ‖R‖ ≤ 1 ∧
                 (∀ a, ‖a‖ ≤ 2 * ‖R a‖) ∧
                 ∀ y t, 0 < t → closedBall y t ⊆ D →
                   ‖frozenMean volume b R V t y - V y‖ ≤ B * (‖y-x‖ + t) * t := by
  obtain ⟨r,hr,hs⟩ := convex_min_rolling hn hv hg hm
  obtain ⟨B,hB,h⟩ := convex_min_graph_frozen_mean_of_radius hn hv hg hm hr hs
  exact ⟨r,B,hr,hB,hs,h⟩

end Crossing.Contact
end
