module

public import Frontier.PlaneRegularity

@[expose] public section
open Set Filter Metric MeasureTheory MeasureTheory.Measure LiMath.Analysis
open scoped Topology NNReal ContDiff Interval
noncomputable section
namespace Crossing.Contact

variable {K : Set (Model.X 2)} {p u : Model.X 2} {r v : ℝ} {g : Model.X 2 → ℝ}

theorem plane_graph_hessian_lipschitz (hv : 0 < v) (hg : Model.potential g)
    (hm : Model.convexMin g v K) (hr : 0 < r) (hs : InnerSpheres K r)
    (hp : Outer K p u) :
    ∃ L : ℝ≥0, LipschitzOnWith L
      (fderiv ℝ (gradient (tangentHeight K p u))) (ball 0 (r/4)) := by
  let D := ball (0 : tangentSpace u) (r/4)
  let J := fun z : tangentSpace u × ℝ =>
    ((Real.sqrt (1+‖z.1‖^2))^3 * (surfacePressure K g - z.2)) •
      ContinuousLinearMap.id ℝ (tangentSpace u)
  have hJ : ContDiff ℝ 1 J := by
    have hq : ContDiff ℝ 1 (fun z : tangentSpace u × ℝ => 1+‖z.1‖^2) :=
      contDiff_const.add (contDiff_fst.norm_sq ℝ)
    have ht : ContDiff ℝ 1 (fun z : tangentSpace u × ℝ =>
        (Real.sqrt (1+‖z.1‖^2))^3 * (surfacePressure K g - z.2)) :=
      ((hq.sqrt (fun _ => by positivity)).pow 3).mul (contDiff_const.sub contDiff_snd)
    let B : ℝ →L[ℝ] (tangentSpace u →L[ℝ] tangentSpace u) :=
      ContinuousLinearMap.toSpanSingleton ℝ (ContinuousLinearMap.id ℝ (tangentSpace u))
    have hcB : ContDiff ℝ 1 B :=
      @ContinuousLinearMap.contDiff ℝ ℝ (tangentSpace u →L[ℝ] tangentSpace u) _ _ _ _ _ _ B
    exact hcB.comp ht
  let S := closedBall (0 : tangentSpace u) 2 ×ˢ (g '' K)
  have hs' : IsCompact S :=
    (isCompact_closedBall _ _).prod (hm.1.1.image hg.1.locallyLipschitz.continuous)
  obtain ⟨L,hL⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hs'
    hJ.locallyLipschitz.locallyLipschitzOn
  obtain ⟨M,hM⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hm.1.1
    hg.1.locallyLipschitz.locallyLipschitzOn
  have hK : MapsTo (chartSurface K p u) D K := fun w hw =>
    hm.1.1.isClosed.frontier_subset
      ((chartSurface_local (by decide) hm.1 hs hp hr).1 w hw)
  have hm' := hM.comp (chartSurface_local (by decide) hm.1 hs hp hr).2.1 hK
  have hg' := (tangentHeight_regular hm.1 hr hs hp).2.2.2.2
  let P := fun w => (gradient (tangentHeight K p u) w,g (chartSurface K p u w))
  have hP : MapsTo P D S := by
    intro w hw
    refine ⟨?_,_,hK hw,rfl⟩
    change gradient (tangentHeight K p u) w ∈ closedBall (0 : tangentSpace u) 2
    rw [mem_closedBall,dist_zero_right]
    have h := (tangentHeight_normal (by decide : 1 ≤ 2) hm.1 hr hs hp hw).1
    nlinarith
  have h := hL.comp (hg'.prodMk hm') hP
  refine ⟨L * max (Real.toNNReal (18/r)) (M*3),LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_⟩
  rw [(plane_graph_hasFDerivAt hv hg hm hr hs hp hx).fderiv,
    (plane_graph_hasFDerivAt hv hg hm hr hs hp hy).fderiv]
  exact h.dist_le_mul x hx y hy

/-- Every positive-volume planar convex-class minimizer has C² tangent
charts with Lipschitz Hessian. The same radius applies to every contact.
For smooth potentials these actual charts are smooth. -/
theorem convex_min_plane_regular (hv : 0 < v) (hg : Model.potential g)
    (hm : Model.convexMin g v K) :
    ∃ r : ℝ, 0 < r ∧ InnerSpheres K r ∧ ∀ p u, Outer K p u →
      let D := ball (0 : tangentSpace u) (r/4)
      let U := tangentHeight K p u
      ContDiffOn ℝ 2 U D ∧
      (∃ L : ℝ≥0, LipschitzOnWith L (fderiv ℝ (gradient U)) D) ∧
      (∀ w ∈ D, HasFDerivAt (gradient U)
        (planeGraphCurvature K g p u w • ContinuousLinearMap.id ℝ (tangentSpace u)) w) ∧
      (ContDiff ℝ ∞ g → ContDiffOn ℝ ∞ U D) := by
  obtain ⟨r,hr,hs⟩ := convex_min_rolling (by decide : 1 ≤ 2) hv hg hm
  exact ⟨r,hr,hs,fun _ _ hp => ⟨plane_graph_C2 hv hg hm hr hs hp,
    plane_graph_hessian_lipschitz hv hg hm hr hs hp,
    fun _ hw => plane_graph_hasFDerivAt hv hg hm hr hs hp hw,
    plane_graph_smooth hv hg hm hr hs hp⟩⟩

end Crossing.Contact
end
