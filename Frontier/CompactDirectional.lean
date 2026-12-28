import Frontier.LocalJet

/-! A compact subdomain need not be convex. Surround it by a compact
convex set still inside the effective open domain. -/
open Set MeasureTheory Filter Metric
open scoped NNReal ENNReal Topology
noncomputable section
namespace Crossing.Contact
open Crossing.Alex OAI.WeakMTWTransport
variable {n : ℕ} {ψ φ f : Model.X n → ℝ} {S V E : Set (Model.X n)}
    {L : ℝ≥0} {μ : Measure (Model.X n)} {v w : Model.X n}

theorem compact_hull_inside {K : Set (Model.X n)}
    (hK : IsCompact K) (hc : Convex ℝ S) (ho : IsOpen S) (hs : K ⊆ S) :
    IsCompact (closure (convexHull ℝ K)) ∧ closure (convexHull ℝ K) ⊆ S := by
  obtain ⟨R,hR⟩ := hK.isBounded.subset_closedBall (0 : Model.X n)
  have hb := convexHull_min hR (convex_closedBall (0 : Model.X n) R)
  refine ⟨(isCompact_closedBall _ _).of_isClosed_subset isClosed_closure
    (closure_minimal hb isClosed_closedBall),?_⟩
  obtain ⟨r,hr,hrS⟩ := hK.exists_thickening_subset_open ho hs
  intro x hx
  obtain ⟨y,hy,hd⟩ := Metric.mem_closure_iff.mp hx r hr
  have ht : Convex ℝ {z : Model.X n | z+(x-y) ∈ S} := by
    intro a ha b hb c d h₁ h₂ hsum
    change (c • a + d • b) + (x-y) ∈ S
    have he := hc (show a+(x-y) ∈ S from ha) (show b+(x-y) ∈ S from hb) h₁ h₂ hsum
    rwa [smul_add,smul_add,add_add_add_comm,← add_smul,hsum,one_smul] at he
  have hi : K ⊆ {z : Model.X n | z + (x-y) ∈ S} := by
    intro z hz
    apply hrS
    refine mem_thickening_iff.mpr ⟨z,hz,?_⟩
    simpa only [dist_eq_norm,add_sub_cancel_left] using hd
  have h : y + (x-y) ∈ S := convexHull_min hi ht hy
  simpa using h

theorem convex_directional_on (hc : ConvexOn ℝ S ψ)
    (ho : IsOpen V) (hk : IsCompact (closure V)) (hi : closure V ⊆ interior S) :
    ∀ v : Model.X n, ∃ μ : Measure (Model.X n), μ.Regular ∧
        DirectionalMeasureOn V (gradient ψ) v v μ := by
  obtain ⟨hK,hsub⟩ := compact_hull_inside hk hc.1.interior isOpen_interior hi
  have hs : V ⊆ closure (convexHull ℝ (closure V)) :=
    subset_closure.trans ((subset_convexHull ℝ _).trans subset_closure)
  obtain ⟨L,hL⟩ := (hc.locallyLipschitzOn_interior.mono hsub).exists_lipschitzOnWith_of_compact hK
  intro v
  rcases V.eq_empty_or_nonempty with h | h
  · subst V
    obtain ⟨μ,hμ,hm⟩ := convex_directional_measure (convexOn_const (0 : ℝ) (convex_univ))
      (L := 0) (LipschitzWith.const _) v
    exact ⟨μ,hμ,hm.localize_gradient ho (eqOn_empty _ _)⟩
  obtain ⟨φ,hφ,hd,he⟩ := convex_lipschitz_extension
    (hc.subset (hsub.trans interior_subset) (convex_convexHull ℝ _).closure)
    hL (h.mono hs)
  obtain ⟨μ,hμ,hm⟩ := convex_directional_measure hd hφ v
  exact ⟨μ,hμ,hm.localize_gradient ho (he.mono hs)⟩

end Crossing.Contact
end
