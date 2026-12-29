module

public import Frontier.GraphCoercive
public import Frontier.RankComparison
public import Frontier.PlaneStationary
public import Frontier.ChordPositive

@[expose] public section

/-! Positive principal curvatures and the pointwise pressure equation
for C² defining functions in all dimensions at least two. -/
open Set Filter Metric LiMath.Analysis
open scoped Topology NNReal ContDiff
noncomputable section
namespace Crossing.Contact

variable {n : ℕ} {K : Set (Model.X n)} {g : Model.X n → ℝ} {v r c : ℝ} {p u : Model.X n}

private theorem chartCoordinate_subtype (hu : ‖u‖ = 1) (z : tangentSpace u) :
    chartCoordinate hu (z : Model.X n) = z := by
  apply Subtype.ext
  change P u z = _
  rw [P_apply,show inner ℝ u (z : Model.X n) = 0 from z.2,zero_smul,sub_zero]

theorem convex_min_shape_pressure (hn : 1 ≤ n) (hv : 0 < v)
    (hg : Model.potential g) (hm : Model.convexMin g v K)
    (hr : 0 < r) (hi : InnerSpheres K r) (hp : Outer K p u) :
    let φ := ambientGraphLevel K p hp.2.1
    let H := fderiv ℝ (gradient (tangentHeight K p u)) 0
    Model.normal φ p = u ∧
    fderiv ℝ (Model.normal φ) p =
      (tangentSpace u).subtypeL.comp (H.comp (chartCoordinate hp.2.1)) ∧
    Model.divField (Model.normal φ) p + g p = surfacePressure K g := by
  intro φ H
  obtain ⟨_,_,h0,hg0,_⟩ := tangentHeight_regular hm.1 hr hi hp
  have hz : chartSurface K p u 0 = p := by
    change p + ((0 : tangentSpace u) : Model.X n) - tangentHeight K p u 0 • u = _
    rw [h0]
    simp
  have hm0 : (0 : tangentSpace u) ∈ ball 0 (r/4) := mem_ball_self (by positivity)
  have hd := ((convex_min_graph_gradient_C1 hn hv hg hm hr hi hp).differentiableOn
    one_ne_zero).differentiableAt (isOpen_ball.mem_nhds hm0)
  have hN : Model.normal φ p = u := by
    rw [Model.normal, (ambientGraphLevel_center hm.1 hr hi hp).2,hp.2.1,inv_one,one_smul]
  have he := ambientGraphLevel_normal_derivative hm.1 hr hi hp hd.hasFDerivAt
  refine ⟨hN,he,?_⟩
  have htrace : Model.divField (Model.normal φ) p =
      LinearMap.trace ℝ (tangentSpace u) H.toLinearMap := by
    rw [divField_eq_traceDiv,traceDiv,he,ContinuousLinearMap.toLinearMap_comp,
      LinearMap.trace_comp_comm']
    congr 1
    apply LinearMap.ext
    intro z
    change H (chartCoordinate hp.2.1 (z : Model.X n)) = H z
    rw [chartCoordinate_subtype]
  have hflux : fderiv ℝ graphSlopeFlux (0 : tangentSpace u) =
      ContinuousLinearMap.id ℝ _ := by
    apply ContinuousLinearMap.ext
    intro z
    simp [graphSlopeFlux_fderiv]
  have h := ((convex_min_graph_classical_of_radius hn hv hg hm hr hi hp).2 _ hm0).2
  rw [hg0,hflux,hz] at h
  rw [htrace]
  exact h

theorem convex_min_shape_lower (hn : 1 ≤ n) (hv : 0 < v)
    (hg : Model.potential g) (hm : Model.convexMin g v K)
    (hr : 0 < r) (hi : InnerSpheres K r) (hp : Outer K p u)
    (hc : 0 < c) (hq : QuadraticSupport K c)
    (w : Model.X n) (hw : inner ℝ u w = 0) :
    let φ := ambientGraphLevel K p hp.2.1
    2*c*‖w‖^2 ≤ inner ℝ (fderiv ℝ (Model.normal φ) p w) w := by
  intro φ
  rw [(convex_min_shape_pressure hn hv hg hm hr hi hp).2.1]
  let z : tangentSpace u := ⟨w,hw⟩
  have he : chartCoordinate hp.2.1 w = z := chartCoordinate_subtype hp.2.1 z
  rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,he]
  exact convex_min_graph_hessian_lower hn hv hg hm hr hi hp hc hq
    (mem_ball_self (by positivity : 0 < r/4)) z

/-- Classical level surfaces with one uniform positive curvature lower
bound, on the actual convex-class minimizer. -/
theorem convex_min_positive_levels (hn : 2 ≤ n) (hv : 0 < v)
    (hg : Model.potential g) (hm : Model.convexMin g v K) :
    ∃ r d : ℝ, 0 < r ∧ 0 < d ∧ InnerSpheres K r ∧
    ∀ x ∈ frontier K, ∃ φ : Model.X n → ℝ,
      ContDiffOn ℝ 2 φ (ball x (r/4)) ∧ φ x = 0 ∧
      (∀ y ∈ ball x (r/4), (y ∈ K ↔ φ y ≤ 0) ∧ gradient φ y ≠ 0) ∧
      (∀ w : Model.X n, inner ℝ (Model.normal φ x) w = 0 →
        d*‖w‖^2 ≤ inner ℝ (fderiv ℝ (Model.normal φ) x w) w) ∧
      Model.divField (Model.normal φ) x + g x = surfacePressure K g := by
  have hn' : 1 ≤ n := by omega
  obtain ⟨c,hc,hq⟩ := convex_min_quadratic_support hn hv hg hm
  obtain ⟨r,hr,hi,hall⟩ := convex_min_charts hn' hv hg hm
  refine ⟨r,2*c,hr,by positivity,hi,?_⟩
  intro x hx
  obtain ⟨u,hp,_⟩ := hall x hx
  obtain ⟨hN,_,he⟩ := convex_min_shape_pressure hn' hv hg hm hr hi hp
  refine ⟨ambientGraphLevel K x hp.2.1,ambientGraphLevel_regular hp.2.1
    (convex_min_graph_classical_of_radius hn' hv hg hm hr hi hp).1,
    (ambientGraphLevel_center hm.1 hr hi hp).1,
    fun _ hy => ⟨ambientGraphLevel_region hm.1 hr hi hp hy,
      ambientGraphLevel_nonzero hm.1 hr hi hp hy⟩,?_,he⟩
  intro w hw
  rw [hN] at hw
  exact convex_min_shape_lower hn' hv hg hm hr hi hp hc hq w hw

theorem convex_min_positive_chord_charts (hn : 2 ≤ n) (hv : 0 < v)
    (hg : Model.potential g) (hm : Model.convexMin g v K) :
    PositiveChordCharts K := by
  obtain ⟨r,d,hr,hd,_,h⟩ := convex_min_positive_levels hn hv hg hm
  refine ⟨hm.1,?_⟩
  intro p hp
  obtain ⟨φ,hφ,h0,hK,hc,_⟩ := h p hp
  refine ⟨ball p (r/4),φ,isOpen_ball,mem_ball_self (by positivity),hφ,h0,hK,?_⟩
  intro w hw ht
  exact (mul_pos hd (pow_pos (norm_pos_iff.mpr hw) 2)).trans_le (hc w ht)

end Crossing.Contact
end
