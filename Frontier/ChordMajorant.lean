module

public import Frontier.ApproxCoupling

@[expose] public section

/-! The auxiliary potential in the level approximation is not assumed
convex. Refit only the interior values, leaving its Euler equation intact. -/
open Set Filter Metric MeasureTheory LiMath.Analysis
open scoped Topology ContDiff NNReal ENNReal Pointwise
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K S : Set (Model.X n)} {x y z p u v : Model.X n}
  {g k φ H : Model.X n → ℝ} {r R c b a s h t M ε : ℝ}


theorem stationary_geometry_majorant (h : StationaryGeometry g K b)
    (hm : ∀ x ∈ frontier K, b - g x ≤ M) :
    ∃ f : Model.X n → ℝ, StationaryGeometry f K 0 ∧ ConvexOn ℝ K f ∧
      ∀ x ∈ K, 0 - f x ≤ M := by
  classical
  let F := fun x => if x ∈ frontier K then b - g x else M
  obtain ⟨c,hc,hq⟩ := geometric_support_gap_of_stationary h
  have hsc := strict_of_support_gap h.1.1.isClosed h.1.2.1 h.1.2.2 hc hq
  have hF (x) (_hx : x ∈ K) : F x ≤ M := by
    unfold F
    split
    · exact hm x ‹_›
    · exact le_rfl
  have hconc : ConcaveOn ℝ K F := concave_of_lower_frontier hsc
    (concaveOn_const M h.1.2.1)
    (fun x hx => ite_eq_right (show x ∉ frontier K from fun h => h.2 hx)) hF
  refine ⟨-F,⟨h.1,?_⟩,hconc.neg,fun x hx => by simpa using hF x hx⟩
  intro x hx
  obtain ⟨V,φ,hv,hxv,hs,hz,hr,hp,he⟩ := h.2 x hx
  refine ⟨V,φ,hv,hxv,hs,hz,hr,hp,?_⟩
  rw [Pi.neg_apply,show F x = b - g x from ite_eq_left hx]
  linarith only [he]

theorem stationary_geometry_of_residual
    (h : Model.stationary (fun x => b - H x) K b)
    (he : ∀ x ∈ frontier K, |H x + g x - b| ≤ ε)
    (hm : ∀ x ∈ K, b - g x ≤ M) (hε : ε ≤ 1) :
    ∃ f : Model.X n → ℝ, StationaryGeometry f K 0 ∧ ConvexOn ℝ K f ∧
      ∀ x ∈ K, 0 - f x ≤ M+1 := by
  apply stationary_geometry_majorant (stationary_geometry h)
  intro x hx
  linarith only [(abs_le.mp (he x hx)).2,hm x (h.1.1.isClosed.frontier_subset hx),hε]

end Crossing.Contact
end
