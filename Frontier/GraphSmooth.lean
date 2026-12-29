module

public import Frontier.GraphBootstrap
public import Frontier.GraphActualPDE
public import Frontier.GraphInterior

@[expose] public section

/-! Smoothness of the actual minimizing graph in every finite dimension. -/
open Set Metric
open scoped ContDiff
noncomputable section
namespace Crossing.Contact

variable {n : ℕ} {K : Set (Model.X n)} {p u : Model.X n} {r v : ℝ} {g : Model.X n → ℝ}

/-- On each tangent chart the Euler equation bootstraps without assuming
strict curvature, higher graph regularity or regularity of any competing set. -/
theorem convex_min_graph_smooth_of_radius (hn : 1 ≤ n) (hv : 0 < v)
    (hg : Model.potential g) (hm : Model.convexMin g v K)
    (hr : 0 < r) (hi : InnerSpheres K r) (hp : Outer K p u) (hg' : ContDiff ℝ ∞ g) :
    let U := tangentHeight K p u
    let D := ball (0 : tangentSpace u) (r/4)
    ContDiffOn ℝ ∞ U D ∧ ContDiffOn ℝ ∞ (gradient U) D := by
  intro U D
  obtain ⟨C,Q,F,hc,hq,hpde,hf⟩ := convex_min_graph_pde hn hv hg hm hr hi hp hg'
  have hV := graph_pde_smooth hc hq hpde hf (convex_min_graph_gradient_C1 hn hv hg hm hr hi hp)
  have hd := (tangentHeight_regular hm.1 hr hi hp).2.1.differentiableOn one_ne_zero
  refine ⟨contDiffOn_infty.mpr ?_,hV⟩
  intro k
  exact (height_succ_of_gradient isOpen_ball hd ((contDiffOn_infty.mp hV) k)).of_le
    (le_add_of_nonneg_right (by simp))

theorem convex_min_graph_smooth (hn : 1 ≤ n) (hv : 0 < v)
    (hg : Model.potential g) (hm : Model.convexMin g v K) (hg' : ContDiff ℝ ∞ g) :
    ∃ r : ℝ, 0 < r ∧ InnerSpheres K r ∧ ∀ p u, Outer K p u →
      let U := tangentHeight K p u
      let D := ball (0 : tangentSpace u) (r/4)
      ContDiffOn ℝ ∞ U D ∧ ContDiffOn ℝ ∞ (gradient U) D := by
  obtain ⟨r,hr,hi⟩ := convex_min_rolling hn hv hg hm
  exact ⟨r,hr,hi,fun _ _ hp => convex_min_graph_smooth_of_radius hn hv hg hm hr hi hp hg'⟩

end Crossing.Contact
end
