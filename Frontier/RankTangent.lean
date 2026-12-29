module

public import Frontier.RankIntegrated

@[expose] public section

/-! A common ambient Lipschitz bound works for every tangent space. -/
open Set Filter Metric MeasureTheory MeasureTheory.Measure LiMath.Analysis
open scoped Topology ContDiff NNReal ENNReal
noncomputable section
namespace Crossing.Contact

variable {T : Type*} [NormedAddCommGroup T] [InnerProductSpace ℝ T] [FiniteDimensional ℝ T]
  {V : T → ℝ} {F : T → T} {A : T → T →L[ℝ] T} {x : T}
  {φ q : ℝ → ℝ} {R ε l B L M : ℝ}

variable {n : ℕ} {K : Set (Model.X n)} {g : Model.X n → ℝ}
  {p u : Model.X n} {r v : ℝ} {b : tangentSpace u} {P C : ℝ≥0}

theorem rank_axis_ae [MeasurableSpace T] [BorelSpace T] (hA : LipschitzOnWith C A (ball 0 R))
    (ha : A 0 = ContinuousLinearMap.id ℝ T) (hc : (C:ℝ) = M) (hR : 0 < R) :
    ∀ᵐ x ∂volume.restrict (ball (0:T) R), DifferentiableAt ℝ A x ∧
      ‖fderiv ℝ A x‖ ≤ M ∧ ‖A x - ContinuousLinearMap.id ℝ T‖ ≤ M*‖x‖ := by
  filter_upwards [ae_restrict_mem measurableSet_ball,
    hA.ae_differentiableWithinAt (μ := volume) measurableSet_ball] with x hx hd
  have hl := norm_fderiv_le_of_lipschitzOn ℝ (x₀ := x) (f := A) (s := ball 0 R) (isOpen_ball.mem_nhds hx) hA
  have h := lipschitzOnWith_iff_norm_sub_le.mp hA hx (mem_ball_self hR)
  rw [ha,hc,sub_zero] at h
  exact ⟨hd.differentiableAt (isOpen_ball.mem_nhds hx),hl.trans_eq hc,h⟩

set_option maxHeartbeats 500000 in
theorem rank_tangent_data
    (hn : 1 ≤ n) (hv : 0 < v) (hg : Model.potential g) (hm : Model.convexMin g v K)
    (hr : 0 < r) (hi : InnerSpheres K r) (ho : Outer K p u)
    (hR : 0 < R) (hR' : R ≤ r/16)
    (hP : LipschitzOnWith P g K)
    (hC : LipschitzOnWith C (fderiv ℝ graphSlopeFlux) (closedBall (0 : Model.X n) 2))
    (hb : b ∈ ball (0 : tangentSpace u) (R/4)) :
    let U := tangentHeight K p u
    let A := fun x => fderiv ℝ graphSlopeFlux (gradient U x)
    let V := rankDiff U b
    let F := rankDiff (graphSlopeFlux ∘ gradient U) b
    ∀ᵐ x ∂volume.restrict (ball (0 : tangentSpace u) R),
      RankData A V F ((C:ℝ)*(18/r)) ((C:ℝ)*(4*(18/r))) (P:ℝ) x := by
  intro U A V F
  have hsub : ball (0 : tangentSpace u) R ⊆ ball 0 (r/4/4) := ball_subset_ball (by linarith)
  have hsub' : ball (0 : tangentSpace u) R ⊆ ball 0 (r/4) := ball_subset_ball (by linarith)
  have hb' : b ∈ ball (0 : tangentSpace u) (r/4/4) := ball_subset_ball (by linarith) hb
  obtain ⟨_,_,_,hzero,hl⟩ := tangentHeight_regular hm.1 hr hi ho
  have ha : A 0 = ContinuousLinearMap.id ℝ (tangentSpace u) := by
    apply ContinuousLinearMap.ext
    intro w
    change fderiv ℝ graphSlopeFlux (gradient (tangentHeight K p u) 0) w = w
    rw [hzero,graphSlopeFlux_fderiv]
    simp
  have hCt := graphSlopeFlux_tangent_lip u hC
  have hU : ∀ w ∈ ball (0 : tangentSpace u) (r/4), 1 + ‖gradient U w‖^2 ≤ 4 :=
    fun w hw => (tangentHeight_normal hn hm.1 hr hi ho hw).1
  have hA : LipschitzOnWith (C * Real.toNNReal (18/r)) A (ball (0 : tangentSpace u) R) := by
    apply hCt.comp (hl.mono hsub')
    intro a hw
    rw [mem_closedBall,dist_zero_right]
    exact le_of_sq_le_sq (by linarith only [hU a (hsub' hw)]) (by norm_num)
  have hp := rankDiff_pressure_ae hn hv hg hm hr hi ho hP hb'
  have hreal : (↑(C * Real.toNNReal (18/r)) : ℝ) = (C:ℝ)*(18/r) := by
    rw [NNReal.coe_mul,Real.coe_toNNReal _ (by positivity)]
  have hAe := rank_axis_ae hA ha hreal hR
  filter_upwards [ae_restrict_mem measurableSet_ball,hAe,ae_mono
    (Measure.restrict_mono hsub le_rfl) hp] with x hx hd hw
  obtain ⟨hnn,hV,hdr⟩ := rankDiff_tangent_drift hn hm.1 hr hi ho hCt (hsub hx) hb'
  have he := graphSlopeFlux_elliptic _ (hU _ (hsub' hx))
  refine ⟨hV,hw.1,hd.1,graphSlopeFlux_symmetric _,fun y => (he y).2,
    hd.2.1,hd.2.2,(he x).1,hnn,hw.2,?_⟩
  rw [mul_assoc (C:ℝ)]
  exact hdr

end Crossing.Contact
end
