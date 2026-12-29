module

public import Frontier.Model
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Choose

@[expose] public section

/-! Uniform mass in all directions from an interior point of the support hull.
The sets witnessing the directions may vary, but all lie in one bounded ball.
No boundedness or finite-volume hypothesis on the measurable set is needed. -/

open Set Filter Metric MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace Crossing.Contact

variable {n : ℕ} {E : Set (Model.X n)} {y : Model.X n}

/-- A ball in the convex hull supplies the same strict projection threshold
in every direction. Otherwise a closed half-space contains the whole hull. -/
private theorem directionMass_support_point {r : ℝ} (hr : 0 < r)
    (hb : ball y r ⊆ convexHull ℝ (volume.restrict E).support)
    {u : Model.X n} (hu : ‖u‖ = 1) :
    ∃ x ∈ (volume.restrict E).support, r/4 < inner ℝ u (x-y) := by
  by_contra! h
  let H := {x : Model.X n | inner ℝ u x ≤ inner ℝ u y + r/4}
  have hH : Convex ℝ H :=
    convex_halfSpace_le (innerSL ℝ u).toLinearMap.isLinear _
  have hs : (volume.restrict E).support ⊆ H := by
    intro x hx
    have he := h x hx
    rw [inner_sub_right] at he
    change inner ℝ u x ≤ inner ℝ u y + r/4
    linarith only [he]
  have hmem : y + (r/2) • u ∈ ball y r := by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (half_pos hr).le, hu, mul_one]
    exact half_lt_self hr
  have hcut : inner ℝ u (y + (r/2) • u) ≤ inner ℝ u y + r/4 :=
    convexHull_min hs hH (hb hmem)
  rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    hu, one_pow, mul_one] at hcut
  linarith only [hcut, hr]

/-- A neighbourhood of a support point gives one set with positive volume
which works simultaneously for a neighbourhood of directions. -/
private theorem directionMass_local (hE : MeasurableSet E) {r : ℝ} (hr : 0 < r)
    (hb : ball y r ⊆ convexHull ℝ (volume.restrict E).support)
    (u : Model.X n) (hu : u ∈ sphere (0 : Model.X n) 1) :
    ∃ U ∈ 𝓝 u, ∃ (η T : ℝ) (F : Set (Model.X n)),
      0 < η ∧ 0 < T ∧ MeasurableSet F ∧ F ⊆ E ∩ closedBall 0 T ∧
      ENNReal.ofReal η < volume F ∧ ∀ v ∈ U, ∀ z ∈ F, r/4 < inner ℝ v (z-y) := by
  rw [mem_sphere, dist_zero_right] at hu
  obtain ⟨x,hx,hproj⟩ := directionMass_support_point hr hb hu
  have hop : IsOpen {w : Model.X n × Model.X n | r/4 < inner ℝ w.1 (w.2-y)} :=
    isOpen_lt continuous_const (continuous_fst.inner (continuous_snd.sub continuous_const))
  obtain ⟨U,hU,V,hV,hUV⟩ := mem_nhds_prod_iff.mp
    (hop.mem_nhds (show (u,x) ∈ _ from hproj))
  obtain ⟨s,hs,hsub⟩ := Metric.mem_nhds_iff.mp hV
  let F := ball x s ∩ E
  have hp : 0 < volume F := by
    have hh := (Measure.mem_support_iff_forall x).mp hx (ball x s) (ball_mem_nhds x hs)
    rw [Measure.restrict_apply measurableSet_ball] at hh
    exact hh
  have hf : volume F < ⊤ := (measure_mono inter_subset_left).trans_lt measure_ball_lt_top
  have hm : 0 < (volume F).toReal := ENNReal.toReal_pos hp.ne' hf.ne
  obtain ⟨T,hT,hinc⟩ := (isBounded_ball (x := x) (r := s)).subset_ball_lt 0 0
  refine ⟨U,hU,(volume F).toReal / 2,T,F,half_pos hm,hT,measurableSet_ball.inter hE,
    fun z hz => ⟨hz.2,ball_subset_closedBall (hinc hz.1)⟩,?_,?_⟩
  · by_contra! h
    have h' := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
    rw [ENNReal.toReal_ofReal (half_pos hm).le] at h'
    exact (half_lt_self hm).not_ge h'
  · intro v hv z hz
    exact hUV (show (v,z) ∈ U ×ˢ V from ⟨hv,hsub hz.1⟩)

/-- The witnesses have a common strict projection margin, a common positive
mass lower bound and a common truncation radius. All points of each
witness, not merely almost every point, satisfy the strict inequality. -/
theorem exists_directional_mass (hn : 2 ≤ n) (hE : MeasurableSet E)
    (hy : y ∈ interior (convexHull ℝ (volume.restrict E).support)) :
    ∃ σ η T : ℝ, 0 < σ ∧ 0 < η ∧ 0 < T ∧
      ∀ u : Model.X n, ‖u‖ = 1 →
        ∃ F : Set (Model.X n), MeasurableSet F ∧ F ⊆ E ∩ closedBall 0 T ∧
          ENNReal.ofReal η < volume F ∧ ∀ z ∈ F, σ < inner ℝ u (z-y) := by
  classical
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hy)
  choose! U hU η T F h using directionMass_local hE hr hb
  obtain ⟨s,hs,hcov⟩ := (isCompact_sphere (0 : Model.X n) 1).elim_nhds_subcover U hU
  have hne : s.Nonempty := by
    have h0 : 0 < n := by omega
    have hu : PiLp.single 2 (⟨0,h0⟩ : Fin n) (1 : ℝ) ∈ sphere (0 : Model.X n) 1 := by
      rw [mem_sphere,dist_zero_right,PiLp.norm_single,norm_one]
    obtain ⟨v,hv,_⟩ := mem_iUnion₂.mp (hcov hu)
    exact ⟨v,hv⟩
  obtain ⟨u₁,hu₁,hmin⟩ := s.exists_min_image η hne
  obtain ⟨u₂,hu₂,hmax⟩ := s.exists_max_image T hne
  refine ⟨r/4,η u₁,T u₂,by linarith only [hr],(h u₁ (hs u₁ hu₁)).1,
    (h u₂ (hs u₂ hu₂)).2.1,?_⟩
  intro u hu
  have hum : u ∈ sphere (0 : Model.X n) 1 := by rwa [mem_sphere,dist_zero_right]
  obtain ⟨v,hv,hU'⟩ := mem_iUnion₂.mp (hcov hum)
  obtain ⟨_,_,hm,hsub,hvol,hd⟩ := h v (hs v hv)
  refine ⟨F v,hm,?_,(ENNReal.ofReal_le_ofReal (hmin v hv)).trans_lt hvol,hd u hU'⟩
  exact hsub.trans (inter_subset_inter_right E (closedBall_subset_closedBall (hmax v hv)))

end Crossing.Contact
end
