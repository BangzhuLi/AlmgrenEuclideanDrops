module

public import Frontier.RankPressure

@[expose] public section

/-! The divergence inequality for finite translations follows from the a.e.
Euler equation, for each fixed step independently. No differentiation of
the equation or regularity beyond C¹,¹ of the chart is invoked. -/
open Set Filter Metric MeasureTheory MeasureTheory.Measure LiMath.Analysis
open scoped Topology ContDiff NNReal ENNReal
noncomputable section
namespace Crossing.Contact

variable {T : Type*} [NormedAddCommGroup T] [InnerProductSpace ℝ T] [FiniteDimensional ℝ T]
  {U : T → ℝ} {x y z : T} {L C : ℝ≥0} {R : ℝ}


omit [FiniteDimensional ℝ T] [InnerProductSpace ℝ T] in
theorem rankDiff_inside (hx : x ∈ ball (0:T) (R/4)) (hz : z ∈ ball (0:T) (R/4)) :
    x ∈ ball (0:T) (R/2) ∧ x+z ∈ ball (0:T) (R/2) ∧ x-z ∈ ball (0:T) (R/2) := by
  simp only [mem_ball,dist_zero_right] at *
  exact ⟨by linarith only [hx,norm_nonneg x],
    (norm_add_le _ _).trans_lt (by linarith only [hx,hz]),
    (norm_sub_le _ _).trans_lt (by linarith only [hx,hz])⟩

variable {n : ℕ} {K : Set (Model.X n)} {g : Model.X n → ℝ}
  {p u : Model.X n} {r v : ℝ} {a b : tangentSpace u}

theorem rankDiff_pressure_ae
    (hn : 1 ≤ n) (hv : 0 < v) (hg : Model.potential g) (hm : Model.convexMin g v K)
    (hr : 0 < r) (hi : InnerSpheres K r) (ho : Outer K p u)
    (hL : LipschitzOnWith L g K) (hb : b ∈ ball (0 : tangentSpace u) (r/4/4)) :
    let U := tangentHeight K p u
    let F := graphSlopeFlux ∘ gradient U
    ∀ᵐ a ∂volume.restrict (ball (0 : tangentSpace u) (r/4/4)),
      DifferentiableAt ℝ (rankDiff F b) a ∧ traceDiv (rankDiff F b) a ≤ (L:ℝ)*rankDiff U b a := by
  intro U F
  let D := ball (0 : tangentSpace u) (r/4)
  let P := fun w => w ∈ D → DifferentiableAt ℝ F w ∧
    traceDiv F w + g (chartSurface K p u w) = surfacePressure K g
  have h : ∀ᵐ w ∂volume, P w :=
    (ae_restrict_iff' measurableSet_ball).mp (convex_min_graph_flux_ae hn hv hg hm hr hi ho)
  have hp : ∀ᵐ w ∂volume, P (w+b) := (measurePreserving_add_right volume b).quasiMeasurePreserving.ae h
  have hm' : ∀ᵐ w ∂volume, P (w-b) := (measurePreserving_sub_right volume b).quasiMeasurePreserving.ae h
  rw [ae_restrict_iff' measurableSet_ball]
  filter_upwards [h,hp,hm'] with w hw hwp hwm
  intro ha
  obtain ⟨ha,h₁,h₂⟩ := rankDiff_inside ha hb
  have hsub : ball (0 : tangentSpace u) (r/4/2) ⊆ D := ball_subset_ball (by linarith)
  obtain ⟨hx,ex⟩ := hw (hsub ha)
  obtain ⟨hp,ep⟩ := hwp (hsub h₁)
  obtain ⟨hm₀,em⟩ := hwm (hsub h₂)
  obtain ⟨hd,he⟩ := rankDiff_trace hx hp hm₀
  refine ⟨hd,?_⟩
  rw [he]
  refine le_trans ?_ (rankDiff_potential hn hm.1 hr hi ho hg.1 hL (hsub ha) (hsub h₁) (hsub h₂))
  simp only [rankDiff,Function.comp_apply]
  linarith only [ex,ep,em]

theorem rankDiff_tangent_drift
    (hn : 1 ≤ n) (hk : Model.body K) (hr : 0 < r)
    (hi : InnerSpheres K r) (ho : Outer K p u)
    (hC : LipschitzOnWith C (fderiv ℝ graphSlopeFlux) (closedBall (0 : tangentSpace u) 2))
    (ha : a ∈ ball (0 : tangentSpace u) (r/4/4)) (hb : b ∈ ball (0 : tangentSpace u) (r/4/4)) :
    let U := tangentHeight K p u
    let V := rankDiff U b
    let F := rankDiff (graphSlopeFlux ∘ gradient U) b
    0 ≤ V a ∧ DifferentiableAt ℝ V a ∧
      ‖F a - fderiv ℝ graphSlopeFlux (gradient U a) (gradient V a)‖ ≤
        (C:ℝ) * (4 * (18/r) * V a) := by
  intro U V F
  obtain ⟨hc,hd,_,_,hl⟩ := tangentHeight_regular hk hr hi ho
  obtain ⟨hx,hp,hm⟩ := rankDiff_inside ha hb
  have hsub : ball (0 : tangentSpace u) (r/4/2) ⊆ ball 0 (r/4) := ball_subset_ball (by linarith)
  have hd' : ∀ w ∈ ball (0 : tangentSpace u) (r/4/2), DifferentiableAt ℝ U w :=
    fun _ h => (hd.contDiffAt (isOpen_ball.mem_nhds (hsub h))).differentiableAt one_ne_zero
  have hgrad := rankDiff_gradient (hd' _ hx) (hd' _ hp) (hd' _ hm)
  have hreal : (Real.toNNReal (18/r) : ℝ) = 18/r := Real.coe_toNNReal _ (by positivity)
  have hle := rankDiff_drift hc hd hl (by rw [hreal]; positivity) hC
    (fun _ hw => (tangentHeight_normal hn hk hr hi ho hw).1) hx hp hm
  rw [hreal] at hle
  refine ⟨rankDiff_nonneg hc (hsub hp) (hsub hm),hgrad.differentiableAt,?_⟩
  unfold V
  rw [hgrad.gradient]
  exact hle

end Crossing.Contact
end
