module

public import Mathlib.Analysis.InnerProductSpace.Spectrum

@[expose] public section

namespace Crossing.MetricOT

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X]

/-- The symmetric transport derivative has an orthonormal eigenbasis.
Nonnegative quadratic form and unit determinant exclude zero eigenvalues. -/
theorem eigen_data {A : Module.End ℝ X} (hs : A.IsSymmetric)
    (hp : ∀ x, 0 ≤ inner ℝ (A x) x) (hd : LinearMap.det A = 1) :
    ∃ (e : OrthonormalBasis (Fin (Module.finrank ℝ X)) ℝ X)
      (w : Fin (Module.finrank ℝ X) → ℝ),
      (∀ i, A (e i) = w i • e i) ∧ (∀ i, 0 < w i) ∧ (∏ i, w i) = 1 := by
  let e := hs.eigenvectorBasis rfl
  let w := hs.eigenvalues rfl
  have he (i) : A (e i) = w i • e i := hs.apply_eigenvectorBasis rfl i
  have hw : (∏ i, w i) = 1 := (hs.det_eq_prod_eigenvalues rfl).symm.trans hd
  refine ⟨e, w, he, ?_, hw⟩
  intro i
  have hn : 0 ≤ w i := by
    have h := hp (e i)
    rw [he i, real_inner_smul_left, real_inner_self_eq_norm_sq, e.orthonormal.1 i,
      one_pow, mul_one] at h
    exact h
  refine lt_of_le_of_ne hn ?_
  intro hz
  have hzero : (∏ j, w j) = 0 := Finset.prod_eq_zero (Finset.mem_univ i) hz.symm
  exact one_ne_zero (hw.symm.trans hzero)

end Crossing.MetricOT
