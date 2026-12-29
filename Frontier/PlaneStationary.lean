module

public import Frontier.AmbientShape
public import Frontier.PlaneClassical
public import Frontier.UniformSupport
public import Frontier.ConvexExistence

@[expose] public section

/-! Defining functions and positive curvature on the actual planar
convex-class minimizer. Smoothness of the potential is only required
for the final conversion to the existing Model.stationary interface. -/
open Set Filter Metric LiMath.Analysis
open scoped Topology NNReal ContDiff
noncomputable section
namespace Crossing.Contact

variable {K : Set (Model.X 2)} {p u : Model.X 2} {r v : ℝ} {g : Model.X 2 → ℝ}

theorem plane_shape_operator (hv : 0 < v) (hg : Model.potential g)
    (hm : Model.convexMin g v K) (hr : 0 < r) (hs : InnerSpheres K r)
    (hp : Outer K p u) :
    let φ := ambientGraphLevel K p hp.2.1
    Model.normal φ p = u ∧
    (fderiv ℝ (Model.normal φ) p).toLinearMap = (surfacePressure K g - g p) • P u ∧
    Model.divField (Model.normal φ) p + g p = surfacePressure K g := by
  intro φ
  obtain ⟨_,_,h0,hg0,_⟩ := tangentHeight_regular hm.1 hr hs hp
  have hz : chartSurface K p u 0 = p := by
    change p + ((0 : tangentSpace u) : Model.X 2) - tangentHeight K p u 0 • u = _
    rw [h0]
    simp
  have hd := plane_graph_hasFDerivAt hv hg hm hr hs hp
    (mem_ball_self (by positivity : 0 < r/4))
  rw [show planeGraphCurvature K g p u 0 = surfacePressure K g - g p by
    simp [planeGraphCurvature,hg0,hz]] at hd
  have he := ambientGraphLevel_normal_scalar hm.1 hr hs hp hd
  have htr : LinearMap.trace ℝ (Model.X 2) (P u) = 1 := by
    have h := trace_P (1 : Module.End ℝ (Model.X 2)) u
    rw [one_mul,LinearMap.trace_one,show Module.finrank ℝ (Model.X 2) = 2 by simp [Model.X],
      q,show (1 : Module.End ℝ (Model.X 2)) u = u by rfl,real_inner_self_eq_norm_sq,hp.2.1] at h
    norm_num at h
    exact h
  have hN : Model.normal φ p = u := by
    rw [Model.normal, (ambientGraphLevel_center hm.1 hr hs hp).2,hp.2.1,inv_one,one_smul]
  refine ⟨hN,he,?_⟩
  rw [divField_eq_traceDiv,traceDiv,he,map_smul,htr,smul_eq_mul,mul_one,sub_add_cancel]

/-- The defining function is C², has strictly positive shape operator and
satisfies the pressure equation pointwise. It is smooth for smooth g. -/
theorem convex_min_plane_levels (hv : 0 < v) (hg : Model.potential g)
    (hm : Model.convexMin g v K) (x : Model.X 2) (hx : x ∈ frontier K) :
    ∃ V : Set (Model.X 2), ∃ φ : Model.X 2 → ℝ,
      IsOpen V ∧ x ∈ V ∧ ContDiffOn ℝ 2 φ V ∧
      (ContDiff ℝ ∞ g → ContDiffOn ℝ ∞ φ V) ∧ φ x = 0 ∧
      (∀ y ∈ V, (y ∈ K ↔ φ y ≤ 0) ∧ gradient φ y ≠ 0) ∧
      (∀ w : Model.X 2, w ≠ 0 → inner ℝ (Model.normal φ x) w = 0 →
        0 < inner ℝ (fderiv ℝ (Model.normal φ) x w) w) ∧
      Model.divField (Model.normal φ) x + g x = surfacePressure K g := by
  obtain ⟨r,hr,hs,hall⟩ := convex_min_charts (by decide : 1 ≤ 2) hv hg hm
  obtain ⟨u,hp,_⟩ := hall x hx
  obtain ⟨hN,he,hdiv⟩ := plane_shape_operator hv hg hm hr hs hp
  refine ⟨ball x (r/4),ambientGraphLevel K x hp.2.1,isOpen_ball,
    mem_ball_self (by positivity),ambientGraphLevel_regular hp.2.1 (plane_graph_C2 hv hg hm hr hs hp),
    fun hg' => ambientGraphLevel_regular hp.2.1 (plane_graph_smooth hv hg hm hr hs hp hg'),
    (ambientGraphLevel_center hm.1 hr hs hp).1,
    fun _ hy => ⟨ambientGraphLevel_region hm.1 hr hs hp hy,
      ambientGraphLevel_nonzero hm.1 hr hs hp hy⟩,?_,hdiv⟩
  intro w hw ht
  rw [hN] at ht
  have h : fderiv ℝ (Model.normal (ambientGraphLevel K x hp.2.1)) x w =
      (surfacePressure K g - g x) • P u w := DFunLike.congr_fun he w
  rw [h,P_apply,ht,zero_smul,sub_zero,real_inner_smul_left,real_inner_self_eq_norm_sq]
  exact mul_pos (sub_pos.mpr (convex_min_plane_pressure_positive hv hg hm hp))
    (pow_pos (norm_pos_iff.mpr hw) _)

/-- The full stationary predicate, on the given body itself. -/
theorem convex_min_plane_stationary (hv : 0 < v) (hg : Model.potential g)
    (hm : Model.convexMin g v K) (hg' : ContDiff ℝ ∞ g) :
    Model.stationary g K (surfacePressure K g) := by
  refine ⟨hm.1, ⟨hm.1.1.measurableSet,body_perimeter_lt_top hm.1⟩,?_⟩
  intro x hx
  obtain ⟨V,φ,ho,hx',_,hsm,hrest⟩ := convex_min_plane_levels hv hg hm x hx
  exact ⟨V,φ,ho,hx',hsm hg',hrest⟩

/-- The stable candidate interface for dimension two. -/
theorem plane_candidate : Model.candidate 2 := by
  intro _ g m v hu hv
  have hg := uniform_potential hu
  obtain ⟨K,hK,_⟩ := exists_convex_min (by decide : 1 ≤ 2) hv hg
  exact ⟨⟨K,hK⟩,fun _ hm => ⟨_,convex_min_plane_stationary hv hg hm hu.2.1⟩⟩

end Crossing.Contact
end
