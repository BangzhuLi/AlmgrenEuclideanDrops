module

public import Frontier.RankFlux

@[expose] public section

/-! The compact test field is locally Lipschitz across the edge of the
radial cutoff. No regularity outside the tangent chart is assumed. -/
open Set Filter Metric MeasureTheory MeasureTheory.Measure LiMath.Analysis
open scoped Topology ContDiff NNReal ENNReal
noncomputable section
namespace Crossing.Contact

private theorem rankDiff_local_lip {T E : Type*} [NormedAddCommGroup T]
    [NormedAddCommGroup E] {f : T → E} (hf : LocallyLipschitz f) (b : T) :
    LocallyLipschitz (rankDiff f b) :=
  ((hf.comp (LocallyLipschitz.id.add (LocallyLipschitz.const b))).add
    (hf.comp (LocallyLipschitz.id.sub (LocallyLipschitz.const b)))).sub (hf.add hf)

private theorem rank_flux_lip_aux {T : Type*} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    {U : T → ℝ} {G : T → T} {φ q : ℝ → ℝ}
    (hU : LocallyLipschitz U) (hG : LocallyLipschitz G) (b : T)
    (hφ : LocallyLipschitz φ) (hq : LocallyLipschitz q) :
    LocallyLipschitz (rankFlux (fun a => fderiv ℝ graphSlopeFlux (G a))
      (rankDiff U b) (rankDiff (graphSlopeFlux ∘ G) b) φ q) := by
  have hN : LocallyLipschitz (fun x : T => ‖x‖) := lipschitzWith_one_norm.locallyLipschitz
  have hF : ContDiff ℝ 1 (graphSlopeFlux (T := T)) := graphSlopeFlux_contDiff.of_le (by simp)
  have hD : ContDiff ℝ 1 (fderiv ℝ (graphSlopeFlux (T := T))) :=
    graphSlopeFlux_contDiff.fderiv_right (by simp)
  have hA : ContDiff ℝ 1 (fun p : (T →L[ℝ] T) × T => p.1 p.2) := by fun_prop
  have hS : ContDiff ℝ 1 (fun p : ℝ × T => p.1 • p.2) := by fun_prop
  have hP : ContDiff ℝ 1 (fun p : ℝ × ℝ => p.1 * p.2) := by fun_prop
  have ha := hA.locallyLipschitz.comp
    ((hD.locallyLipschitz.comp hG).prodMk (LocallyLipschitz.id (α := T)))
  have hv := hP.locallyLipschitz.comp ((rankDiff_local_lip hU b).prodMk (hq.comp hN))
  have hf := rankDiff_local_lip (hF.locallyLipschitz.comp hG) b
  exact (hS.locallyLipschitz.comp ((hφ.comp hN).prodMk hf)).add
    (hS.locallyLipschitz.comp (hv.prodMk ha))

theorem rank_flux_locallyLipschitz {n : ℕ} {K : Set (Model.X n)}
    {p u : Model.X n} {r R ε : ℝ} {b : tangentSpace u} {φ q : ℝ → ℝ}
    (_hn : 1 ≤ n) (hk : Model.body K) (hr : 0 < r) (hi : InnerSpheres K r)
    (ho : Outer K p u) (hR : 0 < R) (hR' : R ≤ r/16)
    (hb : b ∈ ball (0 : tangentSpace u) (R/4))
    (hK : RankKernel (Module.finrank ℝ (tangentSpace u)) R ε φ q) :
    let U := tangentHeight K p u
    LocallyLipschitz (rankFlux (fun a => fderiv ℝ graphSlopeFlux (gradient U a))
      (rankDiff U b) (rankDiff (graphSlopeFlux ∘ gradient U) b) φ q) := by
  intro U
  have hs : closedBall (0 : tangentSpace u) (r/8) ⊆ ball 0 (r/4) :=
    closedBall_subset_ball (by linarith only [hr])
  obtain ⟨_,hU,_,_,hG⟩ := tangentHeight_regular hk hr hi ho
  obtain ⟨_,hU'⟩ := (hU.mono hs).exists_lipschitzOnWith (by decide)
    (convex_closedBall _ _) (isCompact_closedBall _ _)
  obtain ⟨U',hl,he⟩ := hU'.extend_finite_dimension
  obtain ⟨G',hl',he'⟩ := (hG.mono hs).extend_finite_dimension
  change EqOn U U' _ at he
  change EqOn (gradient U) G' _ at he'
  suffices hh : rankFlux (fun a => fderiv ℝ graphSlopeFlux (gradient U a))
      (rankDiff U b) (rankDiff (graphSlopeFlux ∘ gradient U) b) φ q =
      rankFlux (fun a => fderiv ℝ graphSlopeFlux (G' a))
        (rankDiff U' b) (rankDiff (graphSlopeFlux ∘ G') b) φ q by
    rw [hh]
    exact rank_flux_lip_aux hl.locallyLipschitz hl'.locallyLipschitz b hK.lipφ hK.lipq
  funext x
  by_cases hx : R ≤ ‖x‖
  · obtain ⟨hh,hq⟩ := hK.zero _ hx
    simp only [rankFlux,hh,hq,mul_zero,zero_smul]
  rw [mem_ball,dist_zero_right] at hb
  have hx' : x ∈ closedBall (0 : tangentSpace u) (r/8) := by
    rw [mem_closedBall,dist_zero_right]
    linarith only [hx,hR',hR]
  have hp : x+b ∈ closedBall (0 : tangentSpace u) (r/8) := by
    rw [mem_closedBall,dist_zero_right]
    linarith only [norm_add_le x b,hx,hR',hR,hb]
  have hm : x-b ∈ closedBall (0 : tangentSpace u) (r/8) := by
    rw [mem_closedBall,dist_zero_right]
    linarith only [norm_sub_le x b,hx,hR',hR,hb]
  simp only [rankFlux,rankDiff,Function.comp_apply,he hp,he hm,he hx',he' hp,he' hm,he' hx']

end Crossing.Contact
end
