module

public import Frontier.GraphInterior
public import Frontier.PowerIteration
public import Frontier.PowerHolder

@[expose] public section

/-! Interior C²,β on a convex-class minimizer, for every 0 < β < 1. -/
open Set Metric MeasureTheory LiMath.Analysis
open scoped Topology ContDiff
noncomputable section
namespace Crossing.Contact

variable {n : ℕ} {K : Set (Model.X n)} {g : Model.X n → ℝ} {v r s β : ℝ} {p u : Model.X n}

theorem convex_min_graph_hessian_holder (hn : 1 ≤ n) (hv : 0 < v)
    (hg : Model.potential g) (hm : Model.convexMin g v K)
    (hr : 0 < r) (hi : InnerSpheres K r) (hp : Outer K p u) (hs : s < r/4)
    (hβ : 0 < β) (hβ' : β < 1) :
    let H := fderiv ℝ (gradient (tangentHeight K p u))
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ ball (0 : tangentSpace u) s,
      ∀ y ∈ ball (0 : tangentSpace u) s, ‖H x - H y‖ ≤ M * ‖x-y‖ ^ β := by
  intro H
  let V := gradient (tangentHeight K p u)
  let D := ball (0 : tangentSpace u) (r/4)
  obtain ⟨B,hB,h⟩ := convex_min_graph_frozen_mean_of_radius hn hv hg hm hr hi
  obtain ⟨hl,b,hb,hb'⟩ := h p u hp
  have hd : ∀ x ∈ D, DifferentiableAt ℝ V x := by
    have hc := convex_min_graph_gradient_C1 hn hv hg hm hr hi hp
    exact fun x hx => (hc.differentiableOn one_ne_zero).differentiableAt
      (isOpen_ball.mem_nhds hx)
  refine holder_of_power_oscillations (V := V)
    (L := (Real.toNNReal (18/r) : ℝ)) ?_ ?_ hβ hβ'
  · exact fun x hx => norm_fderiv_le_of_lipschitzOn ℝ
      (isOpen_ball.mem_nhds (ball_subset_ball hs.le hx)) hl
  intro k
  refine power_oscillation_of_frozen_mean hl hd hb hB.le ?_ k hs
  intro x hx
  obtain ⟨_,hD,hN,hc,hf⟩ := hb' x hx
  exact ⟨_,hD,hN,hc,hf⟩

/-- All exponents and all smaller chart radii on the same physical body.
The modulus may depend on the chart, the chosen interior radius and β. -/
theorem convex_min_graph_all_holder (hn : 1 ≤ n) (hv : 0 < v)
    (hg : Model.potential g) (hm : Model.convexMin g v K) :
    ∃ r : ℝ, 0 < r ∧ InnerSpheres K r ∧ ∀ p u, Outer K p u →
      let U := tangentHeight K p u
      let H := fderiv ℝ (gradient U)
      ContDiffOn ℝ 2 U (ball 0 (r/4)) ∧
      ∀ s : ℝ, s < r/4 → ∀ β : ℝ, 0 < β → β < 1 → ∃ M : ℝ, 0 ≤ M ∧
        ∀ x ∈ ball (0 : tangentSpace u) s, ∀ y ∈ ball (0 : tangentSpace u) s,
          ‖H x - H y‖ ≤ M * ‖x-y‖ ^ β := by
  obtain ⟨r,hr,hi⟩ := convex_min_rolling hn hv hg hm
  refine ⟨r,hr,hi,?_⟩
  intro p u hp U H
  exact ⟨(convex_min_graph_classical_of_radius hn hv hg hm hr hi hp).1,
    fun _ hs _ hβ hβ' => convex_min_graph_hessian_holder hn hv hg hm hr hi hp hs hβ hβ'⟩

end Crossing.Contact
end
