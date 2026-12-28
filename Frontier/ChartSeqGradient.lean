import Frontier.ChartSeqCauchy

/-! Interior convergence of the gradients of tangent heights at
a common normal. The contact points are allowed to move. -/
open Set Filter Metric MeasureTheory LiMath.Analysis
open scoped Topology ContDiff NNReal ENNReal
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K : Set (Model.X n)} {g : Model.X n → ℝ}
  {r v M s β : ℝ} {p u : Model.X n} {L : ℝ≥0}
variable {S : ℕ → Set (Model.X n)} {f : ℕ → Model.X n → ℝ} {q : ℕ → Model.X n}

theorem chart_sequence_gradient_tendsto (hk : Model.body K) (hb : ∀ j, Model.body (S j))
    (hr : 0 < r) (hi : InnerSpheres K r) (hi' : ∀ j, InnerSpheres (S j) r)
    (hp : Outer K p u) (hq : ∀ j, Outer (S j) (q j) u)
    (hlim : TendstoUniformlyOn (fun j => tangentHeight (S j) (q j) u)
      (tangentHeight K p u) atTop (ball (0 : tangentSpace u) (r/4)))
    (hs : s < r/4) :
    TendstoUniformlyOn (fun j => gradient (tangentHeight (S j) (q j) u))
      (gradient (tangentHeight K p u)) atTop (ball (0 : tangentSpace u) s) := by
  let D := ball (0 : tangentSpace u) (r/4)
  let L := Real.toNNReal (18/r)
  have hd (E : Set (Model.X n)) (z : Model.X n) (hE : Model.body E) (h : InnerSpheres E r)
      (hz : Outer E z u) :
      (∀ x ∈ D, DifferentiableAt ℝ (tangentHeight E z u) x) ∧
      ∀ x ∈ D, ∀ y ∈ D, ‖fderiv ℝ (tangentHeight E z u) x -
        fderiv ℝ (tangentHeight E z u) y‖ ≤ (L:ℝ) * ‖x-y‖ ^ (1:ℝ) := by
    obtain ⟨_,hc,_,_,hl⟩ := tangentHeight_regular hE hr h hz
    refine ⟨fun x hx => (hc.differentiableOn one_ne_zero).differentiableAt
      (isOpen_ball.mem_nhds hx),?_⟩
    intro x hx y hy
    rw [Real.rpow_one]
    have hn := lipschitzOnWith_iff_norm_sub_le.mp hl hx hy
    have he := (InnerProductSpace.toDual ℝ (tangentSpace u)).symm.isometry.dist_eq
      (fderiv ℝ (tangentHeight E z u) x) (fderiv ℝ (tangentHeight E z u) y)
    rw [dist_eq_norm,dist_eq_norm] at he
    exact he.symm.trans_le hn
  have h₀ := hd _ _ hk hi hp
  have h₁ (i) := hd _ _ (hb i) (hi' i) (hq i)
  have hc := chart_derivative_tendsto hs L.coe_nonneg one_pos (fun i => (h₁ i).1) h₀.1
    hlim (fun i => (h₁ i).2) h₀.2
  exact (InnerProductSpace.toDual ℝ (tangentSpace u)).symm.isometry.uniformContinuous.comp_tendstoUniformlyOn hc

end Crossing.Contact
end