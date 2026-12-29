module

public import Frontier.RankStationary

@[expose] public section

/-! Uniformity over the entire boundary. The tangent spaces vary with
the normal. Restricting the ambient derivative bound avoids making the
constants depend on the choice of tangent plane. -/
open Set Filter Metric MeasureTheory MeasureTheory.Measure LiMath.Analysis
open scoped Topology ContDiff NNReal ENNReal
noncomputable section
namespace Crossing.Contact

variable {T : Type*} [NormedAddCommGroup T] [InnerProductSpace ℝ T] [FiniteDimensional ℝ T]
  {U : T → ℝ} {x y z : T} {L C : ℝ≥0} {R : ℝ}

variable {n : ℕ} {K : Set (Model.X n)} {g : Model.X n → ℝ}
  {p u : Model.X n} {r v : ℝ}

theorem graphSlopeFlux_tangent_deriv (x w : tangentSpace u) :
    (fderiv ℝ graphSlopeFlux x w : Model.X n) =
      fderiv ℝ graphSlopeFlux (x : Model.X n) (w : Model.X n) := by
  rw [graphSlopeFlux_fderiv,graphSlopeFlux_fderiv]
  rfl

theorem graphSlopeFlux_tangent_lip (u : Model.X n)
    (hC : LipschitzOnWith C (fderiv ℝ graphSlopeFlux) (closedBall (0 : Model.X n) 2)) :
    LipschitzOnWith C (fderiv ℝ graphSlopeFlux) (closedBall (0 : tangentSpace u) 2) := by
  rw [lipschitzOnWith_iff_norm_sub_le]
  intro x hx y hy
  have hx' : (x : Model.X n) ∈ closedBall 0 2 := by
    rw [mem_closedBall,dist_zero_right] at hx ⊢
    exact hx
  have hy' : (y : Model.X n) ∈ closedBall 0 2 := by
    rw [mem_closedBall,dist_zero_right] at hy ⊢
    exact hy
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro w
  have h := (lipschitzOnWith_iff_norm_sub_le.mp hC hx' hy')
  let D := fderiv ℝ graphSlopeFlux (x : Model.X n) - fderiv ℝ graphSlopeFlux (y : Model.X n)
  have hv := (D.le_opNorm (w : Model.X n)).trans
    (mul_le_mul_of_nonneg_right h (norm_nonneg _))
  rw [_root_.sub_apply]
  change ‖(fderiv ℝ graphSlopeFlux x w : Model.X n) -
    (fderiv ℝ graphSlopeFlux y w : Model.X n)‖ ≤ _
  rw [graphSlopeFlux_tangent_deriv,graphSlopeFlux_tangent_deriv]
  exact hv

/-- Every convex minimizer supplies finite difference supersolutions
with uniform constants. The exceptional sets may depend on the step. -/
theorem convex_min_rank_differences
    (hn : 1 ≤ n) (hv : 0 < v) (hg : Model.potential g) (hm : Model.convexMin g v K)
    (hr : 0 < r) (hi : InnerSpheres K r) :
    ∃ L C : ℝ≥0, ∀ p u, Outer K p u →
      let U := tangentHeight K p u
      let A := fun a => fderiv ℝ graphSlopeFlux (gradient U a)
      let D := ball (0 : tangentSpace u) (r/4/4)
      ∀ b ∈ D,
        let V := rankDiff U b
        let F := rankDiff (graphSlopeFlux ∘ gradient U) b
        (∀ a ∈ D, 0 ≤ V a ∧ DifferentiableAt ℝ V a ∧
          ‖F a - A a (gradient V a)‖ ≤ (C:ℝ) * (4 * (18/r) * V a)) ∧
        ∀ᵐ a ∂volume.restrict D, DifferentiableAt ℝ F a ∧
          traceDiv F a ≤ (L:ℝ)*V a := by
  obtain ⟨L,hL⟩ := hg.1.locallyLipschitz.locallyLipschitzOn.exists_lipschitzOnWith_of_compact hm.1.1
  obtain ⟨C,hC⟩ := graphSlopeFlux_diff_lip (Model.X n)
  refine ⟨L,C,?_⟩
  intro p u ho U A D b hb V F
  exact ⟨fun _ ha => rankDiff_tangent_drift hn hm.1 hr hi ho
    (graphSlopeFlux_tangent_lip u hC) ha hb,
    rankDiff_pressure_ae hn hv hg hm hr hi ho hL hb⟩

end Crossing.Contact
end
