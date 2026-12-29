module

public import LiMath.Geometry.Transport27
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

/-! Root control of a finite spectrum from its trace excess.
No choice of basis or simultaneous diagonalization enters the scalar estimates. -/
open Finset
noncomputable section
namespace Crossing.MetricOT
variable {ι : Type*} [Fintype ι]

/-- AM–GM for the square roots controls their total squared displacement.
This applies also to an empty family or a product strictly larger than one. -/
theorem root_excess_le (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hp : 1 ≤ ∏ i, w i) :
    ∑ i, (Real.sqrt (w i) - 1)^2 ≤ (∑ i, w i) - Fintype.card ι := by
  have hprod : 1 ≤ ∏ i, Real.sqrt (w i) := by
    rw [← Real.sqrt_prod univ (fun i _ => hw i)]
    simpa using Real.sqrt_le_sqrt hp
  have hsum := LiMath.Geometry.Transport27.trace_nonneg (fun i => Real.sqrt (w i))
    (fun _ => Real.sqrt_nonneg _) hprod
  have heq : (∑ i, (Real.sqrt (w i) - 1)^2) =
      (∑ i, (w i - 1)) - 2 * (∑ i, (Real.sqrt (w i) - 1)) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    linarith only [Real.sq_sqrt (hw i)]
  have hcard : (∑ i, (w i - 1)) = (∑ i, w i) - Fintype.card ι := by
    simp [Finset.sum_sub_distrib]
  rw [heq, hcard]
  exact sub_le_self _ (mul_nonneg (by norm_num) hsum)

/-- The cut is defined even when the excess exceeds one. -/
theorem root_cut_bounds (e : ℝ) :
    let t := max 0 (1 - Real.sqrt e)
    0 ≤ t ∧ t ≤ 1 ∧ 1 - t^2 ≤ 2 * Real.sqrt e := by
  intro t
  have ht : 1 - Real.sqrt e ≤ t := le_max_right _ _
  exact ⟨le_max_left _ _, max_le zero_le_one (sub_le_self _ (Real.sqrt_nonneg _)),
    by linarith only [ht, sq_nonneg (1-t)]⟩

/-- One nonnegative eigenvalue and a bound on its root displacement.
The gap after cutting is nonnegative, with no division by the eigenvalue. -/
theorem root_cut_gap {x e : ℝ} (hx : 0 ≤ x) (he : (Real.sqrt x - 1)^2 ≤ e) :
    let t := max 0 (1 - Real.sqrt e)
    0 ≤ x - t^2 ∧ (x - t^2)^2 ≤ 16 * e * x := by
  intro t
  have h0 := (sq_nonneg _).trans he
  have habs : |Real.sqrt x - 1| ≤ Real.sqrt e := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt he
  obtain ⟨hl,hu⟩ := abs_le.mp habs
  have ht : 1 - Real.sqrt e ≤ t := le_max_right _ _
  have ht0 : 0 ≤ t := le_max_left _ _
  have htx : t ≤ Real.sqrt x := max_le (Real.sqrt_nonneg _) (by linarith only [hl])
  have h₁ : Real.sqrt x - t ≤ 2 * Real.sqrt e := by linarith only [hu, ht]
  have h₂ : Real.sqrt x + t ≤ 2 * Real.sqrt x := by linarith only [htx]
  have hfact : x - t^2 = (Real.sqrt x - t) * (Real.sqrt x + t) := by
    linarith only [Real.sq_sqrt hx]
  have hnonneg : 0 ≤ x - t^2 := hfact.symm ▸
    mul_nonneg (sub_nonneg.mpr htx) (add_nonneg (Real.sqrt_nonneg x) ht0)
  have hbound : x - t^2 ≤ 2 * Real.sqrt e * (2 * Real.sqrt x) := by
    rw [hfact]
    exact mul_le_mul h₁ h₂ (add_nonneg (Real.sqrt_nonneg x) ht0) (by positivity)
  refine ⟨hnonneg, (pow_le_pow_left₀ hnonneg hbound 2).trans_eq ?_⟩
  rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt h0, Real.sq_sqrt hx]
  ring

/-- The single coefficient t² works simultaneously for the whole
determinant-one spectrum. -/
theorem root_excess (w : ι → ℝ) (hw : ∀ i, 0 < w i) (hp : (∏ i, w i) = 1) :
    let e := (∑ i, w i) - (Fintype.card ι : ℝ)
    let t := max 0 (1 - Real.sqrt e)
    0 ≤ e ∧ (∑ i, (Real.sqrt (w i) - 1)^2) ≤ e ∧
    0 ≤ t ∧ t ≤ 1 ∧ 1 - t^2 ≤ 2 * Real.sqrt e ∧
    ∀ i, (w i - t^2)^2 ≤ 16 * e * w i := by
  intro e t
  have hs := root_excess_le w (fun i => (hw i).le) hp.ge
  obtain ⟨ht, ht', he⟩ := root_cut_bounds e
  refine ⟨(Finset.sum_nonneg (fun _ _ => sq_nonneg _)).trans hs, hs, ht, ht', he, ?_⟩
  intro i
  have hi : (Real.sqrt (w i) - 1)^2 ≤ e :=
    (Finset.single_le_sum (f := fun j => (Real.sqrt (w j) - 1)^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans hs
  exact (root_cut_gap (hw i).le hi).2

end Crossing.MetricOT
end
