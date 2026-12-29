module

public import Frontier.TangentGraphEuler
public import Frontier.Normal

@[expose] public section

/-! Freeze the curvature equation on a tangent chart. Removing the
area factor leaves a rank-one perturbation, with no dimension factor. -/
open Set Filter Metric MeasureTheory LiMath.Analysis
open scoped Topology NNReal ContDiff
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian

section Trace
variable {T : Type*} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
  [FiniteDimensional ℝ T]

/-- Exact normalized curvature operator, without a symmetry hypothesis
on the endomorphism supplied to the trace. -/
theorem graphSlopeFlux_weighted_trace (z : T) (H : T →L[ℝ] T) :
    W z * LinearMap.trace ℝ T ((fderiv ℝ graphSlopeFlux z).comp H).toLinearMap =
    LinearMap.trace ℝ T H.toLinearMap - inner ℝ (normal z) (H (normal z)) := by
  let l := (innerSL ℝ (normal z)).toLinearMap.comp H.toLinearMap
  have he : ((fderiv ℝ graphSlopeFlux z).comp H).toLinearMap =
      (W z)⁻¹ • (H.toLinearMap - l.smulRight (normal z)) := by
    change ((fderiv ℝ normal z).comp H).toLinearMap = _
    rw [(normal_deriv z).fderiv]
    rfl
  rw [he,map_smul,map_sub,LinearMap.trace_smulRight,smul_eq_mul,
    mul_inv_cancel_left₀ (W_pos z).ne']
  rfl

omit [FiniteDimensional ℝ T] in
private theorem rank_one_difference_bound (H : T →L[ℝ] T) (z w : T) :
    |inner ℝ (normal w) (H (normal w)) - inner ℝ (normal z) (H (normal z))| ≤
      2 * ‖H‖ * ‖normal z - normal w‖ := by
  have h₁ := (abs_real_inner_le_norm (normal w) (H (normal w - normal z))).trans
    ((mul_le_of_le_one_left (norm_nonneg _) (norm_normal_lt_one _).le).trans
      (H.le_opNorm _))
  have h₂ := (abs_real_inner_le_norm (normal w - normal z) (H (normal z))).trans
    (mul_le_mul_of_nonneg_left ((H.le_opNorm _).trans
      (mul_le_of_le_one_right (norm_nonneg _) (norm_normal_lt_one _).le)) (norm_nonneg _))
  rw [map_sub,inner_sub_right] at h₁
  rw [inner_sub_left] at h₂
  rw [norm_sub_rev]
  refine (abs_sub_le _ (inner ℝ (normal w) (H (normal z))) _).trans ?_
  linarith only [h₁,h₂]

private theorem tangent_W_lipschitz : LipschitzWith 1 (W (X := T)) := by
  refine lipschitzWith_of_nnnorm_fderiv_le (𝕜 := ℝ)
    (fun v => (W_gradient v).differentiableAt) ?_
  intro v
  change ‖fderiv ℝ W v‖ ≤ (1:ℝ)
  rw [(W_gradient v).hasFDerivAt.fderiv]
  simpa using (norm_normal_lt_one v).le

/-- Only the curvature at the unfrozen point w appears on the right. -/
theorem graphSlopeFlux_frozen_bound (z w : T) (H : T →L[ℝ] T) :
    let q := fun v => LinearMap.trace ℝ T ((fderiv ℝ graphSlopeFlux v).comp H).toLinearMap
    |q z - q w| ≤ 2 * ‖H‖ * ‖graphSlopeFlux z - graphSlopeFlux w‖ + |q w| * ‖z-w‖ := by
  intro q
  have h₁ : 1 ≤ W z := by nlinarith only [W_pos z,W_sq z,sq_nonneg ‖z‖]
  have hd := lipschitzWith_iff_norm_sub_le.mp tangent_W_lipschitz w z
  rw [NNReal.coe_one,one_mul,Real.norm_eq_abs,norm_sub_rev] at hd
  have he : W z * (q z - q w) =
      inner ℝ (normal w) (H (normal w)) - inner ℝ (normal z) (H (normal z)) +
        q w * (W w - W z) := by
    unfold q
    linarith only [graphSlopeFlux_weighted_trace z H,graphSlopeFlux_weighted_trace w H]
  refine (le_mul_of_one_le_left (abs_nonneg _) h₁).trans ?_
  rw [← abs_of_pos (W_pos z),← abs_mul,he]
  refine (abs_add_le _ _).trans (add_le_add (rank_one_difference_bound H z w) ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left hd (abs_nonneg _)

end Trace

variable {n : ℕ} {K : Set (Model.X n)} {p u : Model.X n}
  {g : Model.X n → ℝ} {r v M : ℝ} {L : ℝ≥0}

/-- A single full-measure set works for all frozen centers in this chart.
The curvature and force bounds refer to the physical body. -/
theorem convex_min_graph_frozen_at (hn : 1 ≤ n) (hv : 0 < v)
    (hg : Model.potential g) (hm : Model.convexMin g v K)
    (hr : 0 < r) (hs : InnerSpheres K r) (hp : Outer K p u)
    (hM : ∀ x ∈ K, |surfacePressure K g - g x| ≤ M)
    (hL : LipschitzOnWith L g K) :
    let U := tangentHeight K p u
    let D := ball (0 : tangentSpace u) (r/4)
    let A := fun x => fderiv ℝ graphSlopeFlux (gradient U x)
    ∀ᵐ y ∂volume.restrict D, DifferentiableAt ℝ (gradient U) y ∧
      ∀ x ∈ D, |traceDiv (A x ∘ gradient U) y +
        g (chartSurface K p u x) - surfacePressure K g| ≤
        (2 * (18/r) * (6/r) + M * (18/r) + L * 3) * ‖y-x‖ := by
  intro U D A
  have hc := chartSurface_local hn hm.1 hs hp hr
  have hmK : MapsTo (chartSurface K p u) D K := fun w hw =>
    hm.1.1.isClosed.frontier_subset (hc.1 w hw)
  have h₁ : LipschitzOnWith (Real.toNNReal (18/r)) (gradient U) D :=
    (tangentHeight_regular hm.1 hr hs hp).2.2.2.2
  have h₂ := graphSlopeFlux_lipschitz hn hm.1 hr hs hp
  have h₃ := hL.comp hc.2.1 hmK
  filter_upwards [ae_restrict_mem measurableSet_ball,
    convex_min_graph_strong_ae hn hv hg hm hr hs hp] with y hy he
  refine ⟨he.1,?_⟩
  intro x hx
  let H := fderiv ℝ (gradient U) y
  let q := fun z => LinearMap.trace ℝ (tangentSpace u) ((A z).comp H).toLinearMap
  have hH : ‖H‖ ≤ 18/r := by
    have h : ‖H‖ ≤ (Real.toNNReal (18/r) : ℝ) :=
      norm_fderiv_le_of_lipschitzOn ℝ (isOpen_ball.mem_nhds hy) h₁
    rwa [Real.coe_toNNReal _ (by positivity)] at h
  have heq : q y + g (chartSurface K p u y) = surfacePressure K g := he.2
  have hq : |q y| ≤ M := by
    rw [show q y = surfacePressure K g - g (chartSurface K p u y) by linarith only [heq]]
    exact hM _ (hmK hy)
  have hgrad := lipschitzOnWith_iff_norm_sub_le.mp h₁ hx hy
  have hflux := lipschitzOnWith_iff_norm_sub_le.mp h₂ hx hy
  have hforce := lipschitzOnWith_iff_norm_sub_le.mp h₃ hx hy
  rw [Real.coe_toNNReal _ (by positivity),norm_sub_rev x y] at hgrad hflux
  rw [NNReal.coe_mul,NNReal.coe_ofNat,Real.norm_eq_abs,norm_sub_rev x y] at hforce
  have hF : |q x - q y| ≤ 2 * ‖H‖ * ‖graphSlopeFlux (gradient U x) -
      graphSlopeFlux (gradient U y)‖ + |q y| * ‖gradient U x - gradient U y‖ :=
    graphSlopeFlux_frozen_bound (gradient U x) (gradient U y) H
  have ha : |q x - q y| ≤ 2 * (18/r) * ((6/r) * ‖y-x‖) +
      M * ((18/r) * ‖y-x‖) := by
    refine hF.trans (add_le_add ?_ ?_)
    · exact mul_le_mul (mul_le_mul_of_nonneg_left hH (by norm_num)) hflux
        (norm_nonneg _) (by positivity)
    · exact mul_le_mul hq hgrad (norm_nonneg _) ((abs_nonneg _).trans hq)
  rw [traceDiv,fderiv_comp y ((A x).differentiableAt) he.1,(A x).fderiv]
  change |q x + g (chartSurface K p u x) - surfacePressure K g| ≤ _
  rw [show q x + g (chartSurface K p u x) - surfacePressure K g =
    (q x - q y) + (g (chartSurface K p u x) - g (chartSurface K p u y)) by linarith only [heq]]
  refine (abs_add_le _ _).trans ?_
  simp only [Function.comp_apply] at hforce
  linarith only [ha,hforce]

/-- Freezing on the actual tangent graph of a convex-class minimizer.
A common radius and error constant work on every tangent chart. -/
theorem convex_min_graph_frozen_uniform_of_radius (hn : 1 ≤ n) (hv : 0 < v)
    (hg : Model.potential g) (hm : Model.convexMin g v K)
    (hr : 0 < r) (hs : InnerSpheres K r) :
    ∃ B : ℝ, 0 < B ∧ ∀ p u, Outer K p u →
      let U := tangentHeight K p u
      let D := ball (0 : tangentSpace u) (r/4)
      let A := fun x => fderiv ℝ graphSlopeFlux (gradient U x)
      LipschitzOnWith (Real.toNNReal (18/r)) (gradient U) D ∧
      (∀ x ∈ D, (∀ a b, inner ℝ (A x a) b = inner ℝ a (A x b)) ∧
        ∀ a, 1/8 * ‖a‖^2 ≤ inner ℝ (A x a) a ∧ inner ℝ (A x a) a ≤ ‖a‖^2) ∧
      ∀ᵐ y ∂volume.restrict D, DifferentiableAt ℝ (gradient U) y ∧
        ∀ x ∈ D, |traceDiv (A x ∘ gradient U) y + g (chartSurface K p u x) -
          surfacePressure K g| ≤ B * ‖y-x‖ := by
  obtain ⟨L,hL⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hm.1.1
    hg.1.locallyLipschitz.locallyLipschitzOn
  have hcont : Continuous (fun z => surfacePressure K g - g z) :=
    continuous_const.sub hg.1.locallyLipschitz.continuous
  obtain ⟨M,hM⟩ := hm.1.1.exists_bound_of_continuousOn hcont.continuousOn
  have hm' (z) (hz : z ∈ K) : |surfacePressure K g - g z| ≤ |M| := by
    rw [← Real.norm_eq_abs]
    exact (hM z hz).trans (le_abs_self _)
  refine ⟨2 * (18/r) * (6/r) + |M| * (18/r) + L * 3,by positivity,?_⟩
  intro p u hp U D A
  refine ⟨(tangentHeight_regular hm.1 hr hs hp).2.2.2.2,?_,
    convex_min_graph_frozen_at hn hv hg hm hr hs hp hm' hL⟩
  intro x hx
  exact ⟨graphSlopeFlux_symmetric _,
    graphSlopeFlux_elliptic _ (tangentHeight_normal hn hm.1 hr hs hp hx).1⟩

theorem convex_min_graph_frozen_uniform (hn : 1 ≤ n) (hv : 0 < v)
    (hg : Model.potential g) (hm : Model.convexMin g v K) :
    ∃ r B : ℝ, 0 < r ∧ 0 < B ∧ InnerSpheres K r ∧ ∀ p u, Outer K p u →
      let U := tangentHeight K p u
      let D := ball (0 : tangentSpace u) (r/4)
      let A := fun x => fderiv ℝ graphSlopeFlux (gradient U x)
      LipschitzOnWith (Real.toNNReal (18/r)) (gradient U) D ∧
      (∀ x ∈ D, (∀ a b, inner ℝ (A x a) b = inner ℝ a (A x b)) ∧
        ∀ a, 1/8 * ‖a‖^2 ≤ inner ℝ (A x a) a ∧ inner ℝ (A x a) a ≤ ‖a‖^2) ∧
      ∀ᵐ y ∂volume.restrict D, DifferentiableAt ℝ (gradient U) y ∧
        ∀ x ∈ D, |traceDiv (A x ∘ gradient U) y + g (chartSurface K p u x) -
          surfacePressure K g| ≤ B * ‖y-x‖ := by
  obtain ⟨r,hr,hs⟩ := convex_min_rolling hn hv hg hm
  obtain ⟨B,hB,h⟩ := convex_min_graph_frozen_uniform_of_radius hn hv hg hm hr hs
  exact ⟨r,B,hr,hB,hs,h⟩

end Crossing.Contact
end
