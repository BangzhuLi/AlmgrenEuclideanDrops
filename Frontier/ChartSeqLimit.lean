import Frontier.ChartSeqGradient
import Frontier.ChartSeqHolder

/-! Paper I Lemma 8.1. Uniform convergence of the gradients and the
Hessians in a common tangent plane follows from uniform convergence
of the chart heights, with any strictly positive interior gap. -/
open Set Filter Metric MeasureTheory LiMath.Analysis
open scoped Topology ContDiff NNReal ENNReal
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K : Set (Model.X n)} {g : Model.X n → ℝ}
  {r v M s β : ℝ} {p u : Model.X n} {L : ℝ≥0}
variable {S : ℕ → Set (Model.X n)} {f : ℕ → Model.X n → ℝ} {q : ℕ → Model.X n}

theorem chart_sequence_C2_tendsto (hn : 1 ≤ n) (hv : 0 < v)
    (hg : Model.potential g) (hm : Model.convexMin g v K)
    (hf : ∀ j, Model.potential (f j)) (hm' : ∀ j, Model.convexMin (f j) v (S j))
    (hr : 0 < r) (hi' : ∀ j, InnerSpheres (S j) r) (hq : ∀ j, Outer (S j) (q j) u)
    (hM : ∀ j, ∀ x ∈ S j, |surfacePressure (S j) (f j) - f j x| ≤ M)
    (hL : ∀ j, LipschitzOnWith L (f j) (S j))
    (hi : InnerSpheres K r) (hp : Outer K p u)
    (hlim : TendstoUniformlyOn (fun j => tangentHeight (S j) (q j) u)
      (tangentHeight K p u) atTop (ball (0 : tangentSpace u) (r/4)))
    (hs : s < r/4) :
    TendstoUniformlyOn (fun j => gradient (tangentHeight (S j) (q j) u))
        (gradient (tangentHeight K p u)) atTop (ball (0 : tangentSpace u) s) ∧
      TendstoUniformlyOn (fun j => fderiv ℝ (gradient (tangentHeight (S j) (q j) u)))
        (fderiv ℝ (gradient (tangentHeight K p u))) atTop (ball (0 : tangentSpace u) s) := by
  have hgrad := fun {d : ℝ} (hd : d < r/4) => chart_sequence_gradient_tendsto hm.1
    (fun i => (hm' i).1) hr hi hi' hp hq hlim hd
  refine ⟨hgrad hs,?_⟩
  obtain ⟨d,hsd,hdr⟩ := exists_between hs
  have hβ : (0:ℝ) < 1/2 := by norm_num
  have hβ' : (1:ℝ)/2 < 1 := by norm_num
  obtain ⟨C,hC,hseq⟩ := chart_sequence_hessian_holder hn hv hf hm' hr hi' hq hM hL hdr hβ hβ'
  obtain ⟨A,_,hbase⟩ := convex_min_graph_hessian_holder hn hv hg hm hr hi hp hdr hβ hβ'
  have hdiff (f₀ : Model.X n → ℝ) (E : Set (Model.X n)) (z : Model.X n)
      (hf₀ : Model.potential f₀) (hE : Model.convexMin f₀ v E)
      (hh : InnerSpheres E r) (hz : Outer E z u) :
      ∀ x ∈ ball (0 : tangentSpace u) d, DifferentiableAt ℝ (gradient (tangentHeight E z u)) x := by
    have hc := convex_min_graph_gradient_C1 hn hv hf₀ hE hr hh hz
    exact fun x hx => (hc.differentiableOn one_ne_zero).differentiableAt
      (isOpen_ball.mem_nhds (ball_subset_ball hdr.le hx))
  refine chart_derivative_tendsto hsd (hC.trans (le_max_left C A)) hβ
    (fun i => hdiff _ _ _ (hf i) (hm' i) (hi' i) (hq i))
    (hdiff _ _ _ hg hm hi hp) (hgrad hdr) ?_ ?_
  · intro i x hx y hy
    exact (hseq i x hx y hy).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  intro x hx y hy
  exact (hbase x hx y hy).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

end Crossing.Contact
end