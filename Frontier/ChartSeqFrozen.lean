import Frontier.GraphHolder

/-! Frozen means with the same explicitly bounded constant and
a single radial unit on a fixed tangent plane for all bodies. -/
open Set Filter Metric MeasureTheory LiMath.Analysis
open scoped Topology ContDiff NNReal ENNReal
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian

variable {n : ℕ} {K : Set (Model.X n)} {g : Model.X n → ℝ}
  {r v M s β : ℝ} {p u : Model.X n} {L : ℝ≥0}

/-- Unlike the existential single-body estimate, the kernel and
the error budget can be fixed before choosing the source. -/
theorem chart_frozen_uniform (hn : 1 ≤ n) (hv : 0 < v)
    (hg : Model.potential g) (hm : Model.convexMin g v K)
    (hr : 0 < r) (hs : InnerSpheres K r) (hp : Outer K p u)
    (hM : ∀ x ∈ K, |surfacePressure K g - g x| ≤ M) (hL : LipschitzOnWith L g K)
    {b : tangentSpace u → ℝ} (hb : RadialUnit volume b) :
    let V := gradient (tangentHeight K p u)
    let D := ball (0 : tangentSpace u) (r/4)
    let B := 2 * (18/r) * (6/r) + M * (18/r) + (L:ℝ) * 3
    ∀ x ∈ D, ∃ R : tangentSpace u →L[ℝ] tangentSpace u, R.det ≠ 0 ∧ ‖R‖ ≤ 1 ∧
      (∀ a, ‖a‖ ≤ 2 * ‖R a‖) ∧ ∀ y t, 0 < t → closedBall y t ⊆ D →
        ‖frozenMean volume b R V t y - V y‖ ≤ 2*(2*B) * (‖y-x‖ + t) * t := by
  intro V D B x hx
  have hM' := (abs_nonneg _).trans (hM _ hp.1)
  have hB : 0 ≤ B := by unfold B; positivity
  have hl : LipschitzOnWith (Real.toNNReal (18/r)) V D :=
    (tangentHeight_regular hm.1 hr hs hp).2.2.2.2
  have he := convex_min_graph_frozen_at hn hv hg hm hr hs hp hM hL
  let R := graphFlatten (V x)
  let A := Jacobian.bend (V x)
  let c := W (V x) * (surfacePressure K g - g (chartSurface K p u x))
  have hz : 1 + ‖V x‖^2 ≤ 4 := (tangentHeight_normal hn hm.1 hr hs hp hx).1
  obtain ⟨hR,hD,hA,hN,hc⟩ := graphFlatten_data _ hz
  have herror : ∀ᵐ y ∂volume.restrict D, (fderiv ℝ V y).toLinearMap.IsSymmetric ∧
      |traceDiv (A ∘ V) y - c| ≤ 2 * B * ‖y-x‖ := by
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
  refine ⟨R,hD,hN,hc,?_⟩
  intro y t ht hi
  have hstep : ‖R‖ * t ≤ t := mul_le_of_le_one_left ht.le hN
  have hi' : closedBall y (‖R‖ * t) ⊆ D :=
    (closedBall_subset_closedBall hstep).trans hi
  refine (frozen_mean_error_bound hl isOpen_ball hb hR hD hA
    (by positivity : 0 ≤ 2 * B) (by norm_num : (0:ℝ) ≤ 2) hc ht hi' herror).trans ?_
  rw [← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (add_le_add_right hstep _) (by positivity)) ht.le

end Crossing.Contact
end