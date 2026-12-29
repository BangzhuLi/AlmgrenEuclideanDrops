module

public import Frontier.ApproxBoundary
public import Frontier.SupportGap

@[expose] public section

/-! Convex extension of the boundary data for a stationary approximant.
No smoothness or continuity of the auxiliary convex function at the
frontier is asserted or needed. The original energy is never changed. -/
open Set
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K : Set (Model.X n)} {g G : Model.X n → ℝ} {a τ : ℝ}

/-- A convex lower translate can be raised on the frontier of a strictly
convex body. This permits *exact* stationary geometry and uniform proximity
to the original convex potential, without postulating convexity of the
ambient extension used to produce the curvature. -/
theorem stationary_convex_boundary_extension
    (h : StationaryGeometry G K a) (hg : ConvexOn ℝ univ g)
    (hτ : 0 ≤ τ) (he : ∀ x ∈ frontier K, |G x - g x| ≤ τ) :
    ∃ q : Model.X n → ℝ, StationaryGeometry q K a ∧ ConvexOn ℝ K q ∧
      (∀ x ∈ frontier K, q x = G x) ∧ ∀ x, |q x - g x| ≤ τ := by
  classical
  obtain ⟨c,hc,hgap⟩ := geometric_support_gap_of_stationary h
  have hs : StrictConvex ℝ K :=
    strict_of_support_gap h.1.1.isClosed h.1.2.1 h.1.2.2 hc hgap
  let q := fun x => if x ∈ frontier K then G x else g x - τ
  have hfr (x) (hx : x ∈ frontier K) : q x = G x := ite_eq_left hx
  have hnear (x) : |q x - g x| ≤ τ := by
    by_cases hx : x ∈ frontier K
    · rw [hfr x hx]
      exact he x hx
    rw [show q x = g x - τ from ite_eq_right hx,show g x - τ - g x = -τ by ring,
      abs_neg,abs_of_nonneg hτ]
  refine ⟨q,⟨h.1,?_⟩,?_,hfr,hnear⟩
  · intro x hx
    obtain ⟨V,φ,hV,hxV,hφ,hz,hl,hp,hlaw⟩ := h.2 x hx
    refine ⟨V,φ,hV,hxV,hφ,hz,hl,hp,?_⟩
    rwa [hfr x hx]
  have hbase : ConcaveOn ℝ K (fun x => τ - g x) :=
    (concaveOn_const τ h.1.2.1).sub (hg.subset (subset_univ _) h.1.2.1)
  have hneg : ConcaveOn ℝ K (-q) := by
    refine concave_of_lower_frontier hs hbase ?_ ?_
    · intro x hx
      have hnf : x ∉ frontier K := fun hz => hz.2 hx
      change -q x = τ - g x
      rw [show q x = g x - τ from ite_eq_right hnf,neg_sub]
    intro x _
    change -q x ≤ τ - g x
    linarith only [(abs_le.mp (hnear x)).1]
  simpa only [neg_neg] using hneg.neg

end Crossing.Contact
end
