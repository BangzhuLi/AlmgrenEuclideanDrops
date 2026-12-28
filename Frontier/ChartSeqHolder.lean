import Frontier.ChartSeqIterate
import Frontier.ChartSeqFrozen

/-! One Hessian Hölder constant along a whole sequence of minimizers
in translated tangent charts with a fixed outer normal. -/
open Set Filter Metric MeasureTheory LiMath.Analysis
open scoped Topology ContDiff NNReal ENNReal
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K : Set (Model.X n)} {g : Model.X n → ℝ}
  {r v M s β : ℝ} {p u : Model.X n} {L : ℝ≥0}
variable {S : ℕ → Set (Model.X n)} {f : ℕ → Model.X n → ℝ} {q : ℕ → Model.X n}

theorem chart_sequence_hessian_holder (hn : 1 ≤ n) (hv : 0 < v)
    (hf : ∀ j, Model.potential (f j)) (hm' : ∀ j, Model.convexMin (f j) v (S j))
    (hr : 0 < r) (hi' : ∀ j, InnerSpheres (S j) r) (hq : ∀ j, Outer (S j) (q j) u)
    (hM : ∀ j, ∀ x ∈ S j, |surfacePressure (S j) (f j) - f j x| ≤ M)
    (hL : ∀ j, LipschitzOnWith L (f j) (S j))
    (hs : s < r/4) (hβ : 0 < β) (hβ' : β < 1) :
    let H := fun j => fderiv ℝ (gradient (tangentHeight (S j) (q j) u))
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j, ∀ x ∈ ball (0 : tangentSpace u) s,
      ∀ y ∈ ball (0 : tangentSpace u) s, ‖H j x - H j y‖ ≤ C * ‖x-y‖ ^ β := by
  intro H
  let D := ball (0 : tangentSpace u) (r/4)
  let V := fun j => gradient (tangentHeight (S j) (q j) u)
  let B := 2 * (18/r) * (6/r) + M * (18/r) + (L:ℝ) * 3
  have hM' := (abs_nonneg _).trans (hM 0 _ (hq 0).1)
  have hB : 0 ≤ 2 * (2 * B) := by unfold B; positivity
  obtain ⟨b,hb⟩ := exists_radial_unit (volume : Measure (tangentSpace u))
  have hl (j) : LipschitzOnWith (Real.toNNReal (18/r)) (V j) D :=
    (tangentHeight_regular (hm' j).1 hr (hi' j) (hq j)).2.2.2.2
  have hd (j) : ∀ z ∈ D, DifferentiableAt ℝ (V j) z := by
    have hc := convex_min_graph_gradient_C1 hn hv (hf j) (hm' j) hr (hi' j) (hq j)
    exact fun z hz => (hc.differentiableOn one_ne_zero).differentiableAt
      (isOpen_ball.mem_nhds hz)
  have hpow (k) := chartSequenceLift_power hl hd hb hB
    (fun j => chart_frozen_uniform hn hv (hf j) (hm' j) hr (hi' j) (hq j)
      (hM j) (hL j) hb) k hs
  obtain ⟨C,hC,hbound⟩ := holder_of_power_oscillations
    (fun z hz => (chartSequenceLift_diff hl hd hs z hz).2) hpow hβ hβ'
  refine ⟨C,hC,?_⟩
  intro j x hx y hy
  refine (chartSequenceLift_lower (hd j x (ball_subset_ball hs.le hx))
    (hd j y (ball_subset_ball hs.le hy))).trans ?_
  have h := hbound _ ⟨j,x,hx,rfl⟩ _ ⟨j,y,hy,rfl⟩
  simpa only [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,sub_self,norm_zero,
    max_eq_right (norm_nonneg _)] using h

end Crossing.Contact
end