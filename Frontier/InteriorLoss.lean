module

public import Frontier.MarginLimit
public import Frontier.InteriorSlopes
public import Frontier.EqualityDefect

@[expose] public section

/-! Strict local loss in the presence of an interior support hull. -/
open Set Filter MeasureTheory Metric LiMath.Analysis
open MeasureTheory.Measure
open scoped Topology ContDiff NNReal ENNReal Pointwise
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K : Set (Model.X n)} {p u x : Model.X n} {r t b : ℝ}
variable {g : Model.X n → ℝ} {v a : ℝ}

variable {E A D : Set (Model.X n)} {y : Model.X n} {ε d B τ : ℝ}
open Crossing.Jacobian Crossing.Alex

/-- The constants are fixed before choosing any approximation. In particular they
do not depend on the diameter of F or any global Lipschitz constant of the transport. -/
theorem uniform_local_loss (hn : 2 ≤ n) (hE : MeasurableSet E) (hk : Model.body K)
    (hy : y ∈ interior (convexHull ℝ (volume.restrict E).support)) :
    ∃ s r T c : ℝ, 0 < s ∧ 0 < r ∧ 0 < c ∧
      ∀ (S F : Set (Model.X n)) (d : ℝ), Model.body S →
        {z | signedSupport K z ≤ -s} ⊆ S → S ⊆ {z | signedSupport K z ≤ s} →
        E ∩ closedBall 0 T ⊆ F → Bornology.IsBounded F → Model.finitePerimeter F →
        DefectRealized S F d →
        ∀ Z, Model.test Z (ball y r) → c * (∫ z in F, traceDiv Z z) ≤ d := by
  obtain ⟨p,s,hs,hball⟩ := signed_inner_ball (by omega : 1 ≤ n) hk
  obtain ⟨R,hR⟩ := (signed_sublevel_compact (by omega : 1 ≤ n) hk s).exists_bound_of_continuousOn
    (continuous_id (X := Model.X n)).continuousOn
  obtain ⟨a,T,B,ha,_,hB,hslope⟩ := interior_slopes_of_push hn hE hy R hs
  obtain ⟨c,hc,hcB⟩ := uniform_normal_margin n hB.le
  refine ⟨s,a/2,T,c,hs,half_pos ha,hc,?_⟩
  intro S F d hS hin hout hsub hbd hf hd Z hz
  obtain ⟨L,u,δ,hl,hu,hδ,_,C,R',φ,Φ,ψ,H,U,J,ht,hdef,hcost⟩ := hd
  have hb : S ⊆ closedBall (0 : Model.X n) R := by
    intro x hx
    rw [mem_closedBall,dist_zero_right]
    exact hR x (hout hx)
  have hψ := hslope F S p u δ ψ hsub hS (hball.trans hin) hb hu hl hδ
    ht.backward.1 ht.backward.2 ht.backward_push
  have hh := inverse_loss_controls_test hbd hf ht.backward.1 ht.backward.2 ht.inverse_hessian.2 ha
    (fun z hz' => gradient_norm_of_subgradient_bound ht.backward.1 hB.le (hψ z hz')) hc hcB hz
  exact hh.trans ((le_add_of_nonneg_right (integral_nonneg_of_ae hdef.nonneg)).trans_eq hcost)


end Crossing.Contact
end
