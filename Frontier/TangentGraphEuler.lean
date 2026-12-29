module

public import Frontier.EulerCharts

@[expose] public section

/-! Divergence form of the prescribed-curvature equation on the actual
tangent graph. No second differentiability of a graph is assumed. -/
open Set Filter Metric MeasureTheory MeasureTheory.Measure LiMath.Analysis
open scoped Topology NNReal ContDiff
noncomputable section
namespace Crossing.Contact

variable {n : ℕ} {K : Set (Model.X n)} {p u : Model.X n} {r : ℝ}
    {w : tangentSpace u}

def tangentHeight (K : Set (Model.X n)) (p u : Model.X n) (z : tangentSpace u) : ℝ :=
  fibreLevel K u (p + (z : Model.X n))

def graphSlopeFlux {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T] (z : T) : T :=
  (Real.sqrt (1 + ‖z‖ ^ 2))⁻¹ • z

theorem tangentHeight_base_mem (p : Model.X n) (hw : w ∈ ball (0 : tangentSpace u) (r/4)) :
    p + (w : Model.X n) ∈ ball p (r/4) := by
  rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
  exact (show ‖w‖ < _ by simpa using hw)

theorem tangentHeight_hasGradient (hk : Model.body K) (hr : 0 < r)
    (hs : InnerSpheres K r) (hp : Outer K p u) (hw : w ∈ ball (0 : tangentSpace u) (r/4)) :
    HasGradientAt (tangentHeight K p u)
      (chartCoordinate hp.2.1 (gradient (fibreLevel K u) (p + (w : Model.X n)))) w := by
  have hw' := tangentHeight_base_mem p hw
  have hd := ((rolling_chart hk hs hp hr).2.1.differentiableOn (by decide) _ hw').differentiableAt
    (isOpen_ball.mem_nhds hw')
  let A := (tangentSpace u).subtypeL
  have ha : HasFDerivAt (fun z : tangentSpace u => p + (z : Model.X n)) A w :=
    A.hasFDerivAt.const_add p
  have hc := hd.hasFDerivAt.comp w ha
  apply hasGradientAt_iff_hasFDerivAt.mpr
  have he : (fderiv ℝ (fibreLevel K u) (p + (w : Model.X n))).comp A =
      InnerProductSpace.toDual ℝ (tangentSpace u)
        (chartCoordinate hp.2.1 (gradient (fibreLevel K u) (p + (w : Model.X n)))) := by
    ext z
    rw [ContinuousLinearMap.comp_apply, hd.hasGradientAt.fderiv_apply,
      InnerProductSpace.toDual_apply_apply, Submodule.coe_inner]
    change inner ℝ _ (z : Model.X n) =
      inner ℝ (P u (gradient (fibreLevel K u) (p + (w : Model.X n)))) (z : Model.X n)
    have hz : inner ℝ u (z : Model.X n) = 0 := z.2
    rw [P_apply, inner_sub_left, real_inner_smul_left, hz, mul_zero, sub_zero]
  rw [← he]
  exact hc

/-- The graph is parametrized by subtracting the convex height in the
outer normal direction. -/
theorem tangentHeight_normal (hn : 1 ≤ n) (hk : Model.body K) (hr : 0 < r)
    (hs : InnerSpheres K r) (hp : Outer K p u) (hw : w ∈ ball (0 : tangentSpace u) (r/4)) :
    let q := gradient (tangentHeight K p u) w
    let N := gradient (signedSupport K) (chartSurface K p u w)
    1 + ‖q‖ ^ 2 ≤ 4 ∧
    N = (Real.sqrt (1 + ‖q‖ ^ 2))⁻¹ • (u + (q : Model.X n)) ∧
    chartCoordinate hp.2.1 N = graphSlopeFlux q ∧
    inner ℝ u N = (Real.sqrt (1 + ‖q‖ ^ 2))⁻¹ := by
  intro q N
  let y := p + (w : Model.X n)
  let b := gradient (fibreLevel K u) y
  obtain ⟨_, _, _, _, hb, hb', ho⟩ :=
    (rolling_chart hk hs hp hr).2.2.2.2.1 y (tangentHeight_base_mem p hw)
  have hb1 : inner ℝ u b = 1 := (real_inner_comm b u).trans hb
  have hq : q = chartCoordinate hp.2.1 b := (tangentHeight_hasGradient hk hr hs hp hw).gradient
  have hsum : u + (q : Model.X n) = b := by
    rw [hq]
    change u + P u b = b
    rw [P_apply, hb1, one_smul, add_sub_cancel]
  have horth : inner ℝ u (q : Model.X n) = 0 := q.2
  have hnorm : ‖b‖ ^ 2 = 1 + ‖q‖ ^ 2 := by
    calc
      ‖b‖ ^ 2 = ‖u + (q : Model.X n)‖ ^ 2 := congrArg (fun z => ‖z‖ ^ 2) hsum.symm
      _ = _ := by rw [norm_add_sq_real, hp.2.1, one_pow, horth]; change _ = 1 + ‖(q : Model.X n)‖ ^ 2; ring
  have hsqrt : Real.sqrt (1 + ‖q‖ ^ 2) = ‖b‖ := by
    rw [← hnorm, Real.sqrt_sq (norm_nonneg _)]
  have hN : N = ‖b‖⁻¹ • b := signedSupport_gradient_outer hn hk hr hs ho
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← hnorm]
    exact (pow_le_pow_left₀ (norm_nonneg b) hb' 2).trans_eq (by norm_num)
  · rw [hsqrt, hsum, hN]
  · rw [hN, map_smul, ← hq, graphSlopeFlux, hsqrt]
  · rw [hN, real_inner_smul_right, hb1, mul_one, hsqrt]

/-- Every vector tangent to the boundary at the graph point is recovered
from its coordinates by the derivative of the graph. -/
theorem chartSurface_lift_tangent (hn : 1 ≤ n) (hk : Model.body K) (hr : 0 < r)
    (hs : InnerSpheres K r) (hp : Outer K p u) (hw : w ∈ ball (0 : tangentSpace u) (r/4)) :
    DifferentiableAt ℝ (chartSurface K p u) w ∧
    ∀ y : Model.X n, inner ℝ (gradient (signedSupport K) (chartSurface K p u w)) y = 0 →
      fderiv ℝ (chartSurface K p u) w (chartCoordinate hp.2.1 y) = y := by
  let q := gradient (tangentHeight K p u) w
  let i := (tangentSpace u).subtypeL
  have hi : HasFDerivAt (fun z : tangentSpace u => p + (z : Model.X n)) i w :=
    i.hasFDerivAt.const_add p
  have hd := (tangentHeight_hasGradient hk hr hs hp hw).hasFDerivAt.differentiableAt
  have hX : HasFDerivAt (chartSurface K p u)
      (i - (fderiv ℝ (tangentHeight K p u) w).smulRight u) w :=
    hi.sub (hd.hasFDerivAt.smul_const u)
  refine ⟨hX.differentiableAt, ?_⟩
  intro y hy
  rw [(tangentHeight_normal hn hk hr hs hp hw).2.1, real_inner_smul_left] at hy
  have hy' : inner ℝ (u + (q : Model.X n)) y = 0 :=
    (mul_eq_zero.mp hy).resolve_left (by positivity)
  have hz : inner ℝ (q : Model.X n) u = 0 := (real_inner_comm _ _).trans q.2
  have hq : inner ℝ q (chartCoordinate hp.2.1 y) = -inner ℝ u y := by
    rw [Submodule.coe_inner]
    change inner ℝ (q : Model.X n) (P u y) = _
    rw [P_apply, inner_sub_right, real_inner_smul_right, hz, mul_zero, sub_zero]
    rw [inner_add_left] at hy'
    exact eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact hy')
  rw [hX.fderiv, _root_.sub_apply, ContinuousLinearMap.smulRight_apply,
    hd.hasGradientAt.fderiv_apply, hq]
  change P u y - (-inner ℝ u y) • u = y
  rw [P_apply, neg_smul, sub_neg_eq_add, sub_add_cancel]

/-- Transport divergence to a different-dimensional parameter space.
The hypothesis only asks that DX times A fix the image of DN. -/
theorem traceDiv_graph_pullback {E T : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup T] [InnerProductSpace ℝ T] [FiniteDimensional ℝ T]
    {X : T → E} {N : E → E} {y : T} (A : E →L[ℝ] T)
    (hx : DifferentiableAt ℝ X y) (hn : DifferentiableAt ℝ N (X y))
    (hfix : ∀ v, fderiv ℝ X y (A (fderiv ℝ N (X y) v)) = fderiv ℝ N (X y) v) :
    DifferentiableAt ℝ (A ∘ N ∘ X) y ∧ traceDiv (A ∘ N ∘ X) y = traceDiv N (X y) := by
  let B := A.comp (fderiv ℝ N (X y))
  let G := fderiv ℝ X y
  have hd : HasFDerivAt (A ∘ N ∘ X) (B.comp G) y :=
    A.hasFDerivAt.comp y (hn.hasFDerivAt.comp y hx.hasFDerivAt)
  have he : G.toLinearMap.comp B.toLinearMap = (fderiv ℝ N (X y)).toLinearMap := by
    ext v
    exact hfix v
  refine ⟨hd.differentiableAt, ?_⟩
  rw [traceDiv, hd.fderiv, ContinuousLinearMap.toLinearMap_comp,
    LinearMap.trace_comp_comm', he, traceDiv]

/-- The sign is positive for the outward normal and the convex height. -/
theorem graph_flux_trace (hn : 1 ≤ n) (hk : Model.body K) (hr : 0 < r)
    (hs : InnerSpheres K r) (hp : Outer K p u) (hw : w ∈ ball (0 : tangentSpace u) (r/4))
    (hd : DifferentiableAt ℝ (gradient (signedSupport K)) (chartSurface K p u w)) :
    let G := graphSlopeFlux ∘ gradient (tangentHeight K p u)
    DifferentiableAt ℝ G w ∧ traceDiv G w = signedMean K (chartSurface K p u w) := by
  intro G
  let N := gradient (signedSupport K)
  let X := chartSurface K p u
  have hmem : -(r/2) < signedSupport K (X w) := by
    rw [signedSupport_frontier hn hk ((chartSurface_local hn hk hs hp hr).1 w hw)]
    exact neg_lt_zero.mpr (half_pos hr)
  have hu : ∀ᶠ x in 𝓝 (X w), ‖N x‖ = 1 := by
    filter_upwards [(isOpen_lt continuous_const (continuous_signedSupport hn hk)).mem_nhds hmem]
      with x hx
    exact ((signed_collar hn hk hr hs).2.1 x hx).1
  have he : G =ᶠ[𝓝 w] chartCoordinate hp.2.1 ∘ N ∘ X := by
    filter_upwards [isOpen_ball.mem_nhds hw] with z hz
    exact (tangentHeight_normal hn hk hr hs hp hz).2.2.1.symm
  obtain ⟨hx, hfix⟩ := chartSurface_lift_tangent hn hk hr hs hp hw
  obtain ⟨h1,h2⟩ := traceDiv_graph_pullback (chartCoordinate hp.2.1) hx hd
    (fun v => hfix _ (unit_derivative_tangent hd.hasFDerivAt hu v))
  refine ⟨h1.congr_of_eventuallyEq he, ?_⟩
  rw [signedMean, divField_eq_traceDiv, traceDiv, he.fderiv_eq]
  exact h2

theorem convex_min_graph_flux_ae {g : Model.X n → ℝ} {v : ℝ}
    (hn : 1 ≤ n) (hv : 0 < v) (hg : Model.potential g)
    (hm : Model.convexMin g v K) (hr : 0 < r)
    (hs : InnerSpheres K r) (hp : Outer K p u) :
    let U := fun w : tangentSpace u => fibreLevel K u (p + (w : Model.X n))
    let F := fun z : tangentSpace u => (Real.sqrt (1 + ‖z‖^2))⁻¹ • z
    ∀ᵐ w ∂(volume.restrict (ball (0 : tangentSpace u) (r/4))),
      DifferentiableAt ℝ (F ∘ gradient U) w ∧
      traceDiv (F ∘ gradient U) w + g (chartSurface K p u w) = surfacePressure K g := by
  intro U F
  have ha := rolling_chart_ae hn hm.1 hr hs hp
    ((signedTrace_ae hn hm.1 hr hs).and (convex_min_prescribed_ae hn hv hg hm))
  filter_upwards [ae_restrict_mem measurableSet_ball,ha] with w hw h
  obtain ⟨h1,h2⟩ := graph_flux_trace hn hm.1 hr hs hp hw h.1.1
  exact ⟨h1, (congrArg (fun z => z + g (chartSurface K p u w)) h2).trans h.2⟩

/-- The convex chart height is C¹ with Lipschitz gradient, with the
orientation and center needed by the tangent PDE. -/
theorem tangentHeight_regular (hk : Model.body K) (hr : 0 < r)
    (hs : InnerSpheres K r) (hp : Outer K p u) :
    let U := tangentHeight K p u
    let D := ball (0 : tangentSpace u) (r/4)
    ConvexOn ℝ D U ∧ ContDiffOn ℝ 1 U D ∧ U 0 = 0 ∧ gradient U 0 = 0 ∧
      LipschitzOnWith (Real.toNNReal (18/r)) (gradient U) D := by
  intro U D
  obtain ⟨hconv,hC,h0,hg,_,hlip,_⟩ := rolling_chart hk hs hp hr
  let A := fun z : tangentSpace u => p + (z : Model.X n)
  have ha : MapsTo A D (ball p (r/4)) := fun _ hz => tangentHeight_base_mem p hz
  have hd : ContDiff ℝ 1 A := contDiff_const.add (tangentSpace u).subtypeL.contDiff
  have hgr (z : tangentSpace u) (hz : z ∈ D) : gradient U z =
      chartCoordinate hp.2.1 (gradient (fibreLevel K u) (A z)) :=
    (tangentHeight_hasGradient hk hr hs hp hz).gradient
  refine ⟨⟨convex_ball _ _, ?_⟩, hC.comp hd.contDiffOn ha, ?_, ?_, ?_⟩
  · intro z hz y hy a b ha' hb' hab
    have he : A (a • z + b • y) = a • A z + b • A y := by
      change p + (a • (z : Model.X n) + b • (y : Model.X n)) =
        a • (p + (z : Model.X n)) + b • (p + (y : Model.X n))
      rw [smul_add, smul_add, add_add_add_comm (a • p), ← add_smul, hab, one_smul]
    change fibreLevel K u (A (a • z + b • y)) ≤ _
    rw [he]
    exact hconv.2 (ha hz) (ha hy) ha' hb' hab
  · simpa only [U, tangentHeight, Submodule.coe_zero, add_zero] using h0
  · rw [hgr 0 (mem_ball_self (by positivity))]
    simp only [A, Submodule.coe_zero, add_zero, hg]
    apply Subtype.ext
    change P u u = 0
    rw [P_apply, real_inner_self_eq_norm_sq, hp.2.1, one_pow, one_smul, sub_self]
  · rw [lipschitzOnWith_iff_norm_sub_le, Real.coe_toNNReal _ (by positivity)]
    intro z hz y hy
    rw [hgr z hz, hgr y hy, ← map_sub]
    have hh := hlip (A z) (ha hz) (A y) (ha hy)
    rw [show A z - A y = (z : Model.X n) - (y : Model.X n) from add_sub_add_left_eq_sub _ _ _] at hh
    exact (le_of_sq_le_sq (P_contract_sq hp.2.1 _) (norm_nonneg _)).trans hh

/-- Inverting the projected normal is legitimate on the chart. This
recovers differentiability of the height gradient at the same points
used for the ambient trace. -/
theorem tangentHeight_gradient_diff (hn : 1 ≤ n) (hk : Model.body K) (hr : 0 < r)
    (hs : InnerSpheres K r) (hp : Outer K p u) (hw : w ∈ ball (0 : tangentSpace u) (r/4))
    (hd : DifferentiableAt ℝ (gradient (signedSupport K)) (chartSurface K p u w)) :
    DifferentiableAt ℝ (gradient (tangentHeight K p u)) w := by
  let V := gradient (signedSupport K) ∘ chartSurface K p u
  have hv : DifferentiableAt ℝ V w :=
    hd.comp w (chartSurface_lift_tangent hn hk hr hs hp hw).1
  have hv' : DifferentiableAt ℝ (fun z => inner ℝ u (V z)) w :=
    (innerSL ℝ u).differentiableAt.comp w hv
  have hne : inner ℝ u (V w) ≠ 0 := by
    dsimp only [V, Function.comp_apply]
    rw [(tangentHeight_normal hn hk hr hs hp hw).2.2.2]
    positivity
  have hA := (chartCoordinate hp.2.1).differentiableAt.comp w hv
  apply ((hv'.inv hne).smul hA).congr_of_eventuallyEq
  filter_upwards [isOpen_ball.mem_nhds hw] with z hz
  obtain ⟨_,_,h1,h2⟩ := tangentHeight_normal hn hk hr hs hp hz
  change gradient (tangentHeight K p u) z = (inner ℝ u (gradient (signedSupport K)
    (chartSurface K p u z)))⁻¹ • chartCoordinate hp.2.1
      (gradient (signedSupport K) (chartSurface K p u z))
  rw [h1, h2, graphSlopeFlux, inv_smul_smul₀ (by positivity)]

theorem graphSlopeFlux_contDiff {T : Type*} [NormedAddCommGroup T] [InnerProductSpace ℝ T] :
    ContDiff ℝ ∞ (graphSlopeFlux (T := T)) := by
  have h : ContDiff ℝ ∞ (fun z : T => Real.sqrt (1 + ‖z‖ ^ 2)) :=
    (contDiff_const.add (contDiff_id.norm_sq ℝ)).sqrt (fun _ => by positivity)
  exact (h.inv (fun _ => by positivity)).smul contDiff_id

/-- Strong non-divergence form, with the derivative of the actual
height gradient and the derivative of the smooth flux. -/
theorem convex_min_graph_strong_ae {g : Model.X n → ℝ} {v : ℝ}
    (hn : 1 ≤ n) (hv : 0 < v) (hg : Model.potential g)
    (hm : Model.convexMin g v K) (hr : 0 < r)
    (hs : InnerSpheres K r) (hp : Outer K p u) :
    let U := tangentHeight K p u
    ∀ᵐ w ∂(volume.restrict (ball (0 : tangentSpace u) (r/4))),
      DifferentiableAt ℝ (gradient U) w ∧
      LinearMap.trace ℝ (tangentSpace u)
        ((fderiv ℝ graphSlopeFlux (gradient U w)).comp (fderiv ℝ (gradient U) w)).toLinearMap
          + g (chartSurface K p u w) = surfacePressure K g := by
  intro U
  have ha := rolling_chart_ae hn hm.1 hr hs hp (signedTrace_ae hn hm.1 hr hs)
  filter_upwards [ae_restrict_mem measurableSet_ball,ha,
    convex_min_graph_flux_ae hn hv hg hm hr hs hp] with w hw hn' he
  have hd := tangentHeight_gradient_diff hn hm.1 hr hs hp hw hn'.1
  refine ⟨hd, ?_⟩
  have hq : traceDiv (graphSlopeFlux ∘ gradient U) w + g (chartSurface K p u w) =
      surfacePressure K g := he.2
  rw [traceDiv, fderiv_comp w (graphSlopeFlux_contDiff.differentiable (by simp) _) hd] at hq
  exact hq

section Flux
variable {T : Type*} [NormedAddCommGroup T] [InnerProductSpace ℝ T]

/-- The derivative of z ↦ z / sqrt (1 + |z|²) in a tangent direction. -/
theorem graphSlopeFlux_fderiv (z y : T) :
    let a := (Real.sqrt (1 + ‖z‖^2))⁻¹
    fderiv ℝ graphSlopeFlux z y = a • y - (a^3 * inner ℝ z y) • z := by
  intro a
  have hid := hasFDerivAt_id (𝕜 := ℝ) z
  have hs := hid.norm_sq.const_add (1 : ℝ)
  have hα : 0 < 1 + ‖z‖^2 := by positivity
  have ha : HasDerivAt (fun x : ℝ => (Real.sqrt x)⁻¹)
      (-(1 / (2 * Real.sqrt (1 + ‖z‖^2))) / (Real.sqrt (1 + ‖z‖^2))^2)
      (1 + ‖z‖^2) := (Real.hasDerivAt_sqrt hα.ne').inv (Real.sqrt_pos.mpr hα).ne'
  have hg := (ha.comp_hasFDerivAt z hs).smul hid
  have he := hg.fderiv
  change fderiv ℝ graphSlopeFlux z = _ at he
  rw [he, _root_.add_apply, ContinuousLinearMap.smulRight_apply]
  simp only [two_smul, _root_.smul_apply, _root_.add_apply, ContinuousLinearMap.id_apply,
    Function.comp_apply, id_eq, ContinuousLinearMap.comp_apply, smul_eq_mul, ← two_mul]
  change a • y + ((-(1 / (2 * Real.sqrt (1 + ‖z‖^2))) / (Real.sqrt (1 + ‖z‖^2))^2) *
    (2 * inner ℝ z y)) • z = _
  rw [sub_eq_add_neg, ← neg_smul]
  congr 2
  unfold a
  ring

theorem graphSlopeFlux_symmetric (z x y : T) :
    inner ℝ (fderiv ℝ graphSlopeFlux z x) y = inner ℝ x (fderiv ℝ graphSlopeFlux z y) := by
  rw [graphSlopeFlux_fderiv, graphSlopeFlux_fderiv]
  rw [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_left,
    real_inner_smul_right, real_inner_smul_right, real_inner_comm x z]
  ring

/-- Uniform ellipticity up to the edge of the slope bound. -/
theorem graphSlopeFlux_elliptic (z : T) (hz : 1 + ‖z‖ ^ 2 ≤ 4) (y : T) :
    (1 : ℝ) / 8 * ‖y‖ ^ 2 ≤ inner ℝ (fderiv ℝ graphSlopeFlux z y) y ∧
    inner ℝ (fderiv ℝ graphSlopeFlux z y) y ≤ ‖y‖ ^ 2 := by
  let b := Real.sqrt (1 + ‖z‖ ^ 2)
  have hb : 0 < b := by unfold b; positivity
  have hsq : b ^ 2 = 1 + ‖z‖ ^ 2 := Real.sq_sqrt (by positivity)
  have h1 : 1 ≤ b := by nlinarith [sq_nonneg ‖z‖]
  have h2 : b ≤ 2 := by nlinarith
  have h8 : (1 : ℝ) / 8 ≤ b⁻¹ ^ 3 := by
    rw [inv_pow, ← one_div]
    exact one_div_le_one_div_of_le (by positivity) ((pow_le_pow_left₀ hb.le h2 3).trans_eq
      (by norm_num))
  have hbound : b⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
  have hc : (inner ℝ z y)^2 ≤ ‖z‖^2 * ‖y‖^2 := by
    have hi := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm z y) 2
    rwa [sq_abs, mul_pow] at hi
  have ht : inner ℝ (fderiv ℝ graphSlopeFlux z y) y =
      b⁻¹ * ‖y‖^2 - b⁻¹^3 * (inner ℝ z y)^2 := by
    rw [graphSlopeFlux_fderiv]
    rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    unfold b
    ring
  rw [ht]
  constructor
  · refine (mul_le_mul_of_nonneg_right h8 (sq_nonneg _)).trans ?_
    have he : b⁻¹ ^ 3 * ((1 + ‖z‖ ^ 2) * ‖y‖^2) = b⁻¹ * ‖y‖^2 := by
      rw [← hsq]
      field_simp
    rw [← he]
    linarith only [mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ b⁻¹ ^ 3)]
  · exact (sub_le_self _ (by positivity)).trans
      (mul_le_of_le_one_left (sq_nonneg _) hbound)

end Flux

/-- The flux is Lipschitz on the same ball as the height. The bound is
obtained by projecting the geometric normal, not by estimating a Hessian. -/
theorem graphSlopeFlux_lipschitz (hn : 1 ≤ n) (hk : Model.body K) (hr : 0 < r)
    (hs : InnerSpheres K r) (hp : Outer K p u) :
    LipschitzOnWith (Real.toNNReal (6/r))
      (graphSlopeFlux ∘ gradient (tangentHeight K p u)) (ball 0 (r/4)) := by
  have hp' : LipschitzWith 1 (chartCoordinate hp.2.1) := by
    simpa only [sub_zero] using chart_projection_nonexpansive 0 hp.2.1
  have hl := hp'.comp_lipschitzOnWith (chartSurface_local hn hk hs hp hr).2.2
  rw [one_mul] at hl
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  simp only [Function.comp_apply, ← (tangentHeight_normal hn hk hr hs hp hx).2.2.1,
    ← (tangentHeight_normal hn hk hr hs hp hy).2.2.1]
  exact hl.dist_le_mul _ hx _ hy

/-- A single positive radius works in every tangent chart. The ellipticity
and regularity estimates are pointwise on the entire ball. The strong
equation uses volume on the tangent space of the chosen chart. -/
theorem convex_min_tangent_pde {g : Model.X n → ℝ} {v : ℝ}
    (hn : 1 ≤ n) (hv : 0 < v) (hg : Model.potential g) (hm : Model.convexMin g v K) :
    ∃ r : ℝ, 0 < r ∧ InnerSpheres K r ∧ ∀ p u, Outer K p u →
      let U := tangentHeight K p u
      let D := ball (0 : tangentSpace u) (r/4)
      let A := fun w => fderiv ℝ graphSlopeFlux (gradient U w)
      ConvexOn ℝ D U ∧ ContDiffOn ℝ 1 U D ∧ U 0 = 0 ∧ gradient U 0 = 0 ∧
      LipschitzOnWith (Real.toNNReal (18/r)) (gradient U) D ∧
      LipschitzOnWith (Real.toNNReal (6/r)) (graphSlopeFlux ∘ gradient U) D ∧
      (∀ w ∈ D, 1 + ‖gradient U w‖ ^ 2 ≤ 4 ∧
        (∀ x y, inner ℝ (A w x) y = inner ℝ x (A w y)) ∧
        ∀ y, (1 : ℝ) / 8 * ‖y‖ ^ 2 ≤ inner ℝ (A w y) y ∧
          inner ℝ (A w y) y ≤ ‖y‖ ^ 2) ∧
      ∀ᵐ w ∂volume.restrict D, DifferentiableAt ℝ (gradient U) w ∧
        DifferentiableAt ℝ (graphSlopeFlux ∘ gradient U) w ∧
        traceDiv (graphSlopeFlux ∘ gradient U) w + g (chartSurface K p u w) = surfacePressure K g ∧
        LinearMap.trace ℝ (tangentSpace u) ((A w).comp (fderiv ℝ (gradient U) w)).toLinearMap
          + g (chartSurface K p u w) = surfacePressure K g := by
  obtain ⟨r, hr, hs, _⟩ := convex_min_regular hn hv hg hm
  refine ⟨r, hr, hs, ?_⟩
  intro p u hp U D A
  obtain ⟨h1,h2,h3,h4,h5⟩ := tangentHeight_regular hm.1 hr hs hp
  refine ⟨h1,h2,h3,h4,h5,graphSlopeFlux_lipschitz hn hm.1 hr hs hp,?_,?_⟩
  · intro w hw
    have hb := (tangentHeight_normal hn hm.1 hr hs hp hw).1
    exact ⟨hb, graphSlopeFlux_symmetric _, graphSlopeFlux_elliptic _ hb⟩
  · filter_upwards [convex_min_graph_flux_ae hn hv hg hm hr hs hp,
      convex_min_graph_strong_ae hn hv hg hm hr hs hp] with w hq ha
    exact ⟨ha.1,hq.1,hq.2,ha.2⟩

end Crossing.Contact
end
