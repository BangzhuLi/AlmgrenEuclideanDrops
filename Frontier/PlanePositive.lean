module

public import Frontier.PlanePressure
public import Frontier.LocalPropagation

@[expose] public section
open Set Filter Metric MeasureTheory MeasureTheory.Measure LiMath.Analysis
open scoped Topology NNReal ContDiff Interval
noncomputable section
namespace Crossing.Contact

variable {K : Set (Model.X 2)} {p u : Model.X 2} {r v : ℝ} {g : Model.X 2 → ℝ}

theorem plane_zero_pressure_flat (hv : 0 < v) (hg : Model.potential g)
    (hm : Model.convexMin g v K) (hr : 0 < r) (hs : InnerSpheres K r)
    (hp : Outer K p u) (hz : g p = surfacePressure K g) :
    ∃ s : ℝ, 0 < s ∧ ∀ w ∈ ball (0 : tangentSpace u) s,
      p + (w : Model.X 2) ∈ K ∧ g (p + (w : Model.X 2)) = surfacePressure K g := by
  obtain ⟨C,hC,hb⟩ := plane_zero_pressure_bound hv hg hm hr hs hp hz
  obtain ⟨_,hU,hz₁,hz₂,_⟩ := tangentHeight_regular hm.1 hr hs hp
  have hd := hU.differentiableOn (by simp)
  obtain ⟨s,hpos,hlt,hzero⟩ := local_zero_of_hessian_pair_bound hC (by positivity : 0 < r/4)
    hz₁ hz₂ (fun x hx => hd.differentiableAt (isOpen_ball.mem_nhds hx))
    (fun x hx => (plane_graph_hasFDerivAt hv hg hm hr hs hp hx).differentiableAt) hb
  have hstep (w : tangentSpace u) (hw : w ∈ ball 0 s) :
      p + (w : Model.X 2) ∈ K ∧ g (p + (w : Model.X 2)) ≤ surfacePressure K g := by
    have hw' := ball_subset_ball hlt.le hw
    have hk := hm.1.1.isClosed.frontier_subset
      ((chartSurface_local (by decide : 1 ≤ 2) hm.1 hs hp hr).1 w hw')
    have hn := sub_nonneg.mp (plane_pressure_nonnegative hv hg hm hr hs hp hw')
    have he : chartSurface K p u w = p + (w : Model.X 2) := by
      change p + (w : Model.X 2) - tangentHeight K p u w • u = _
      rw [hzero w hw,zero_smul,sub_zero]
    rw [he] at hk hn
    exact ⟨hk,hn⟩
  refine ⟨s,hpos,?_⟩
  intro w hw
  have hmid := hg.1.2 (mem_univ (p + (w : Model.X 2)))
    (mem_univ (p + ((-w : tangentSpace u) : Model.X 2)))
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  rw [show (1/2:ℝ) • (p + (w : Model.X 2)) + (1/2:ℝ) •
      (p + ((-w : tangentSpace u) : Model.X 2)) = p by rw [Submodule.coe_neg]; module,
    smul_eq_mul,smul_eq_mul,hz] at hmid
  have hw' : -w ∈ ball 0 s := by simpa [mem_ball] using hw
  exact ⟨(hstep w hw).1,le_antisymm (hstep w hw).2 (by linarith only [hmid,(hstep (-w) hw').2])⟩

/-- The pressure gap is strictly positive at each point of every
positive-volume planar convex minimizer, even for nonsmooth g. -/
theorem convex_min_plane_pressure_positive (hv : 0 < v) (hg : Model.potential g)
    (hm : Model.convexMin g v K) (hp : Outer K p u) :
    g p < surfacePressure K g := by
  obtain ⟨r,hr,hs⟩ := convex_min_rolling (by decide : 1 ≤ 2) hv hg hm
  have hz : chartSurface K p u 0 = p := by
    change p + ((0 : tangentSpace u) : Model.X 2) - tangentHeight K p u 0 • u = _
    rw [(tangentHeight_regular hm.1 hr hs hp).2.2.1]
    simp
  have hn := sub_nonneg.mp (plane_pressure_nonnegative hv hg hm hr hs hp
    (mem_ball_self (by positivity : 0 < r/4)))
  rw [hz] at hn
  apply hn.lt_of_ne
  intro heq
  let A := K ∩ {z | inner ℝ u (z-p) = 0} ∩ {z | g z = surfacePressure K g}
  have ha : IsCompact A := (hm.1.1.inter_right (isClosed_eq
    (continuous_const.inner (continuous_id.sub continuous_const)) continuous_const)).inter_right
      (isClosed_eq hg.1.locallyLipschitz.continuous continuous_const)
  have hane : A.Nonempty := ⟨p,⟨hp.1,by simp⟩,heq⟩
  let e := lineIsometry (show Module.finrank ℝ (tangentSpace u) = 1 from tangentSpace_dim hp.2.1)
  let d : Model.X 2 := e 1
  obtain ⟨x,hx,hmax⟩ := ha.exists_isMaxOn hane (f := fun z => inner ℝ d z)
    (continuous_const.inner continuous_id).continuousOn
  have ho : Outer K x u := by
    refine ⟨hx.1.1,hp.2.1,fun z h => ?_⟩
    rw [show z-x = (z-p)-(x-p) by abel,inner_sub_right,show inner ℝ u (x-p)=0 from hx.1.2,sub_zero]
    exact hp.2.2 z h
  obtain ⟨s,hpos,hstep⟩ := plane_zero_pressure_flat hv hg hm hr hs ho hx.2
  let w := (s/2) • e 1
  have hw : w ∈ ball 0 s := by
    rw [mem_ball,dist_zero_right]
    unfold w
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (half_pos hpos),e.norm_map,norm_one,mul_one]
    exact half_lt_self hpos
  have hy : x + (w : Model.X 2) ∈ A := by
    refine ⟨⟨(hstep w hw).1,?_⟩,(hstep w hw).2⟩
    change inner ℝ u (x + (w : Model.X 2) - p) = 0
    rw [show x + (w : Model.X 2) - p = (x-p) + (w : Model.X 2) by abel,
      inner_add_right,show inner ℝ u (x-p)=0 from hx.1.2, zero_add]
    exact w.2
  have hn' : ‖d‖ = 1 := by
    change ‖e 1‖ = 1
    rw [e.norm_map,norm_one]
  have hle : inner ℝ d (x + (s/2) • d) ≤ inner ℝ d x := hmax hy
  rw [inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hn',one_pow,mul_one] at hle
  linarith only [hle,hpos]

end Crossing.Contact
end
