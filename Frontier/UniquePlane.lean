module

public import Frontier.BoundaryMotion

@[expose] public section

/-! Support uniqueness at a strict gap, using only uniqueness of the outer normal. -/

namespace Crossing.Contact

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  {K : Set X} {F : X → ℝ} {x : X}

/-- At an attained point strictly below the obstacle the slope is determined
by the supporting normals. No derivative of the normal field is needed. -/
theorem unique_slope_of_outer {v v' : X}
    (hm : ∀ y ∈ K, F y ≤ -(‖y‖^2)/2) (hx : x ∈ K) (hatt : Attained K F x)
    (hgap : F x < -(‖x‖^2)/2)
    (N : X → X) (hN : ∀ y n, Outer K y n → N y = n)
    (hv : ∀ y ∈ K, F x + inner ℝ v (y-x) ≤ F y)
    (hv' : ∀ y ∈ K, F x + inner ℝ v' (y-x) ≤ F y) : v = v' := by
  obtain ⟨k,w,p,hw,h1,hp,hmix,hval⟩ := hatt
  -- Use each affine minorant as its own globally supported function.
  have rep (a : X) (ha : ∀ y ∈ K, F x + inner ℝ a (y-x) ≤ F y) :
      ∃ r : ℝ, ∀ i, p i + a = r • N (p i) := by
    let A : X → ℝ := fun y => F x + inner ℝ a (y-x)
    let u : X → X := fun _ => a
    have hA : A x = F x := by simp [A]
    have hs : Supports A u K := by
      intro y _ z _
      simp only [A, u, inner_sub_right]
      exact le_of_eq (by ring)
    have hobs : ∀ y ∈ K, A y ≤ -(‖y‖^2)/2 := fun y hy => (ha y hy).trans (hm y hy)
    have hr : 0 < radius A u x := by
      apply Real.sqrt_pos.mpr
      rw [hA]
      linarith only [hgap, sq_nonneg ‖x + u x‖]
    refine ⟨radius A u x, fun i => ?_⟩
    have he := contacts_equal hs hobs hx w p hw h1 hp hmix (by rwa [hA]) i
    have ho := radial_outer hs hobs hx (hp i) he hr
    rw [hN _ _ ho, smul_inv_smul₀ hr.ne']
  obtain ⟨r, hr⟩ := rep v hv
  obtain ⟨s, hs⟩ := rep v' hv'
  by_cases he : r = s
  · exact add_left_cancel ((hr 0).trans (by rw [he, ← hs]))
  -- Different radii force a common normal, and hence a single contact point.
  have hdiff (i : Fin (k+1)) : (r-s) • N (p i) = v-v' := by
    rw [sub_smul, ← hr, ← hs, add_sub_add_left_eq_sub]
  have heq (i : Fin (k+1)) : p i = p 0 := by
    have hn : N (p i) = N (p 0) :=
      smul_right_injective X (sub_ne_zero.mpr he) ((hdiff i).trans (hdiff 0).symm)
    exact add_right_cancel ((hr i).trans (by rw [hn, ← hr]))
  have hp0 : p 0 = x := by
    convert hmix using 1
    simp only [heq, ← Finset.sum_smul, h1, one_smul]
  have hconst (i : Fin (k+1)) : p i = x := (heq i).trans hp0
  simp only [hconst, ← Finset.sum_mul, h1, one_mul] at hval
  linarith only [hgap,hval]

variable [FiniteDimensional ℝ X]

/-- The boundary data imply uniqueness of each support at a strict gap. -/
theorem unique_contact_slope {v v' : X} {f : X → ℝ}
    (hm : ∀ y ∈ K, F y ≤ -(‖y‖^2)/2) (hx : x ∈ K) (hatt : Attained K F x)
    (hgap : F x < -(‖x‖^2)/2) (hlaw : BoundaryLaw K f)
    (hv : ∀ y ∈ K, F x + inner ℝ v (y-x) ≤ F y)
    (hv' : ∀ y ∈ K, F x + inner ℝ v' (y-x) ≤ F y) : v = v' := by
  obtain ⟨N,hN⟩ := hlaw
  exact unique_slope_of_outer hm hx hatt hgap N (fun y n ho => (hN y n ho).1) hv hv'

end Crossing.Contact
