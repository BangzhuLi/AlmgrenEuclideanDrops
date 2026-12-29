module

public import Frontier.GeometricGauss

@[expose] public section

/-! A concave majorant of the true curvature on a strictly convex body
can be lowered pointwise on the boundary without losing concavity. -/
open Set Filter MeasureTheory
open scoped Topology
noncomputable section
namespace Crossing.Contact

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {K : Set X} {f H : X → ℝ}

/-- No continuity of the mixed function is needed. -/
theorem concave_of_lower_frontier (hK : StrictConvex ℝ K) (hf : ConcaveOn ℝ K f)
    {F : X → ℝ} (hinter : EqOn F f (interior K)) (hle : ∀ x ∈ K, F x ≤ f x) :
    ConcaveOn ℝ K F := by
  refine ⟨hf.1,?_⟩
  intro x hx y hy a b ha hb hab
  by_cases hxy : x = y
  · subst y
    rw [← add_smul,hab,one_smul,← add_smul,hab,one_smul]
  rcases ha.eq_or_lt with ha'|ha'
  · subst a
    rw [zero_add] at hab
    subst b
    simp
  rcases hb.eq_or_lt with hb'|hb'
  · subst b
    rw [add_zero] at hab
    subst a
    simp
  rw [hinter (hK hx hy hxy ha' hb' hab)]
  refine le_trans ?_ (hf.2 hx hy ha hb hab)
  rw [smul_eq_mul,smul_eq_mul,smul_eq_mul,smul_eq_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (hle x hx) ha)
    (mul_le_mul_of_nonneg_left (hle y hy) hb)

variable [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [μ.IsAddHaarMeasure]

/-- The actual curvature determines the boundary law. The concave function
used by the comparison agrees with the chosen majorant in volume integrals. -/
theorem approx_boundary_law (hK : StrictConvex ℝ K)
    (hf : ConcaveOn ℝ K f) (hlaw : BoundaryLaw K H)
    (hle : ∀ x ∈ frontier K, H x ≤ f x) :
    ∃ F : X → ℝ, ConcaveOn ℝ K F ∧ BoundaryLaw K F ∧ F =ᵐ[μ.restrict K] f := by
  classical
  let F : X → ℝ := fun x => if x ∈ frontier K then H x else f x
  refine ⟨F,concave_of_lower_frontier hK hf ?_ ?_,?_,?_⟩
  · intro x hx
    exact ite_eq_right (show x ∉ frontier K from fun h => h.2 hx)
  · intro x _
    by_cases h : x ∈ frontier K
    · simpa only [F,ite_eq_left h] using hle x h
    · simp only [F,ite_eq_right h,le_refl]
  · obtain ⟨N,hN⟩ := hlaw
    refine ⟨N,?_⟩
    intro y v hv
    have h : F y = H y := ite_eq_left (outer_on_frontier hv)
    rw [h]
    exact hN y v hv
  · apply ae_restrict_of_ae
    filter_upwards [show ∀ᵐ x ∂μ, x ∉ frontier K from ae_iff.mpr
      (by simpa only [not_not,ofPred_mem_eq] using hf.1.addHaar_frontier μ)] with x hx
    exact ite_eq_right hx

end Crossing.Contact
end
