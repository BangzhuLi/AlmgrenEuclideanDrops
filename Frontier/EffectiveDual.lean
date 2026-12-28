import Frontier.Alexandrov

/-! The Fenchel conjugate is treated as a real function only on its
effective domain. No assertion of finiteness on the whole space is used. -/
open Set Filter MeasureTheory MeasureTheory.Measure OAI.WeakMTWTransport
open scoped Topology
noncomputable section
namespace Crossing.Alex
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {φ : X → ℝ}

/-- Domain where the true conjugate is finite. -/
def dualDomain (φ : X → ℝ) : Set X := {y | BddAbove (range fun u => inner ℝ u y - φ u)}

/-- Its values off the effective domain have no meaning. -/
def dualValue (φ : X → ℝ) (y : X) : ℝ := ⨆ u, inner ℝ u y - φ u

theorem dualValue_le {y : X} (hy : y ∈ dualDomain φ) (u : X) :
    inner ℝ u y - φ u ≤ dualValue φ y := le_ciSup hy u

theorem dualValue_convex (φ : X → ℝ) : ConvexOn ℝ (dualDomain φ) (dualValue φ) := by
  have h (x) (hx : x ∈ dualDomain φ) (y) (hy : y ∈ dualDomain φ)
      (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) (h : s+t = 1) (u : X) :
      inner ℝ u (s • x + t • y) - φ u ≤ s * dualValue φ x + t * dualValue φ y := by
    calc
      _ = s * (inner ℝ u x - φ u) + t * (inner ℝ u y - φ u) := by
        rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
        linarith only [congrArg (fun r : ℝ => r * φ u) h]
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (dualValue_le hx u) hs)
        (mul_le_mul_of_nonneg_left (dualValue_le hy u) ht)
  constructor
  · intro x hx y hy s t hs ht he
    refine ⟨s * dualValue φ x + t * dualValue φ y,?_⟩
    rintro _ ⟨u,rfl⟩
    exact h _ hx _ hy _ _ hs ht he u
  · intro x hx y hy s t hs ht he
    exact ciSup_le (h _ hx _ hy _ _ hs ht he)

variable [FiniteDimensional ℝ X]

theorem dualValue_support (hc : ConvexOn ℝ univ φ) {u : X} (hd : DifferentiableAt ℝ φ u) :
    gradient φ u ∈ dualDomain φ ∧
    IsSubgradientOn (dualValue φ) (dualDomain φ) (gradient φ u) u := by
  have hs : IsSubgradientOn φ univ u (gradient φ u) :=
    ConvexProximal.gradient_subgradient hc hd.hasFDerivAt
  have ht (v : X) : inner ℝ v (gradient φ u) - φ v ≤ inner ℝ u (gradient φ u) - φ u := by
    have h := hs v (mem_univ _)
    rw [inner_sub_right,real_inner_comm v,real_inner_comm u] at h
    linarith only [h]
  refine ⟨⟨inner ℝ u (gradient φ u) - φ u,?_⟩,?_⟩
  · rintro _ ⟨v,rfl⟩
    exact ht v
  · intro y hy
    have h : dualValue φ (gradient φ u) ≤ inner ℝ u (gradient φ u) - φ u := ciSup_le ht
    rw [inner_sub_right]
    linarith only [h,dualValue_le hy u]

theorem dualValue_gradient (hc : ConvexOn ℝ univ φ) {u : X} (hd : DifferentiableAt ℝ φ u)
    (hy : gradient φ u ∈ interior (dualDomain φ))
    (hd' : DifferentiableAt ℝ (dualValue φ) (gradient φ u)) :
    gradient (dualValue φ) (gradient φ u) = u := by
  have hs := (dualValue_support hc hd).2
  let f := fun y => dualValue φ y - inner ℝ u y
  have hm : IsLocalMin f (gradient φ u) := by
    filter_upwards [mem_interior_iff_mem_nhds.mp hy] with y h
    have h' := hs y h
    simp only [inner_sub_right] at h'
    dsimp only [f]
    linarith only [h']
  have hdg : HasFDerivAt f (fderiv ℝ (dualValue φ) (gradient φ u) - innerSL ℝ u)
      (gradient φ u) := hd'.hasFDerivAt.sub (innerSL ℝ u).hasFDerivAt
  rw [gradient,sub_eq_zero.mp (hm.hasFDerivAt_eq_zero hdg)]
  exact (InnerProductSpace.toDual ℝ X).symm_apply_apply u

end Crossing.Alex
end
