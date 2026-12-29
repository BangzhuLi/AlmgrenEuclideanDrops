module

public import Mathlib.Analysis.InnerProductSpace.Spectrum

@[expose] public section

/-! A symmetric positive square root for a strictly positive quadratic form. -/

namespace Crossing.MetricOT

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]

/-- Diagonalize the symmetric endomorphism and take the real square root on
each eigenspace. Strict positivity gives invertibility in every finite dimension. -/
theorem positive_root {G : Module.End ℝ X} (hs : G.IsSymmetric)
    (hp : ∀ x, x ≠ 0 → 0 < inner ℝ (G x) x) :
    ∃ S : Module.End ℝ X, S.IsSymmetric ∧ (∀ x, x ≠ 0 → 0 < inner ℝ (S x) x) ∧
      S * S = G ∧ IsUnit S := by
  let n := Module.finrank ℝ X
  let b : OrthonormalBasis (Fin n) ℝ X := hs.eigenvectorBasis rfl
  let d : Fin n → ℝ := hs.eigenvalues rfl
  have hG (i : Fin n) : G (b i) = d i • b i := hs.apply_eigenvectorBasis rfl i
  have hd (i : Fin n) : 0 < d i := by
    have h := hp (b i) (b.orthonormal.ne_zero i)
    rwa [hG, real_inner_smul_left, b.inner_eq_one, mul_one] at h
  let S : Module.End ℝ X := b.toBasis.constr ℝ (fun i => Real.sqrt (d i) • b i)
  have hS (i : Fin n) : S (b i) = Real.sqrt (d i) • b i :=
    b.toBasis.constr_basis ℝ (fun i => Real.sqrt (d i) • b i) i
  have hform (x y : X) : inner ℝ (S x) y =
      ∑ i, Real.sqrt (d i) * (inner ℝ (b i) x * inner ℝ (b i) y) := by
    calc
      _ = inner ℝ (S (∑ i, inner ℝ (b i) x • b i)) y := by rw [b.sum_repr']
      _ = _ := by
        simp only [map_sum, map_smul, hS, sum_inner, real_inner_smul_left]
        exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _
  have hpos (x : X) (hx : x ≠ 0) : 0 < inner ℝ (S x) x := by
    have hn : ∃ i, inner ℝ (b i) x ≠ 0 := by
      by_contra! h
      apply hx
      rw [← b.sum_repr' x]
      simp [h]
    obtain ⟨i, hi⟩ := hn
    rw [hform]
    exact Finset.sum_pos' (fun j _ => mul_nonneg (Real.sqrt_nonneg _) (mul_self_nonneg _))
      ⟨i, Finset.mem_univ i, mul_pos (Real.sqrt_pos.mpr (hd i)) (mul_self_pos.mpr hi)⟩
  refine ⟨S, ?_, hpos, ?_, ?_⟩
  · intro x y
    rw [real_inner_comm (S y) x, hform, hform]
    exact Finset.sum_congr rfl fun i _ => congrArg _ (mul_comm _ _)
  · apply b.toBasis.ext
    intro i
    change S (S (b i)) = G (b i)
    rw [hS, map_smul, hS, smul_smul, Real.mul_self_sqrt (hd i).le, hG]
  · rw [LinearMap.isUnit_iff_ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    by_contra hn
    have h := hpos x hn
    simp [hx] at h

end Crossing.MetricOT
