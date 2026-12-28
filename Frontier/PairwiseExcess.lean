import Frontier.RootExcess

/-! Unit-product spectra. Apply AM–GM to all ordered off-diagonal
pairs, filling the diagonal by ones. A separate two-point variation
controls the variance in each direction. -/
open Finset
noncomputable section
namespace Crossing.MetricOT
variable {ι : Type*} [Fintype ι]

theorem pairwise_excess (w : ι → ℝ) (hw : ∀ i, 0 < w i) (hp : ∏ i, w i = 1) :
    ∑ i, (w i - 1)^2 ≤ ((∑ i, w i) - Fintype.card ι) *
      ((∑ i, w i) + Fintype.card ι - 2) := by
  classical
  let f := fun z : ι × ι => if z.1 = z.2 then (1:ℝ) else w z.1 * w z.2
  have hr (i j : ι) : f (i,j) = (w i * w j) / (if i = j then (w i)^2 else 1) := by
    by_cases h : i = j
    · subst j
      simp [f,sq,(hw i).ne']
    · simp [f,h]
  have hprod : (∏ z, f z) = 1 := by
    rw [Fintype.prod_prod_type]
    simp_rw [hr,prod_div_distrib,prod_mul_distrib]
    simp [hp,prod_pow]
  have hs := LiMath.Geometry.Transport27.trace_nonneg f (by
    rintro ⟨i,j⟩
    simp only [f]
    split
    · exact zero_le_one
    · exact (mul_pos (hw i) (hw j)).le) hprod.ge
  have hrow (i j : ι) : f (i,j) - 1 =
      w i * w j - 1 + (if i = j then 1 - (w i)^2 else 0) := by
    by_cases h : i = j
    · subst j
      simp [f,sq]
    · simp [f,h]
  rw [Fintype.sum_prod_type] at hs
  simp_rw [hrow,sum_add_distrib,sum_sub_distrib,← mul_sum] at hs
  simp [sum_sub_distrib,← sum_mul] at hs
  have hid : (∑ i, (w i - 1)^2) = ∑ i, ((w i)^2 - 2*w i + 1) :=
    sum_congr rfl fun i _ => by ring
  rw [hid,sum_add_distrib,sum_sub_distrib,← mul_sum]
  simp only [sum_const,card_univ,nsmul_eq_mul,mul_one]
  linarith only [hs]

theorem extreme_pair_gap (w : ι → ℝ) (hw : ∀ i, 0 < w i) (hp : ∏ i, w i = 1)
    (i j : ι) (hij : i ≠ j) {u : ℝ} (hu : 0 < u) :
    (w j - u) * (u - w i) ≤ u * ((∑ k, w k) - Fintype.card ι) := by
  classical
  let a := w i * w j / u
  let f := fun k => if k = i then u else if k = j then a else w k
  have hr (k) : f k =
      w k * (if k = i then u/w i else 1) * (if k = j then w i/u else 1) := by
    by_cases h : k = i
    · subst k
      simp [f,hij]
      field_simp [(hw i).ne']
    by_cases h' : k = j
    · subst k
      simp [f,h,a,mul_div_assoc',mul_comm]
    simp [f,h,h']
  have hprod : (∏ k, f k) = 1 := by
    simp_rw [hr,prod_mul_distrib]
    simp [hp]
    field_simp [hu.ne',(hw i).ne']
  have hs := LiMath.Geometry.Transport27.trace_nonneg f (by
    intro k
    have ha : 0 < a := div_pos (mul_pos (hw i) (hw j)) hu
    unfold f
    split_ifs <;> first | exact hu.le | exact ha.le | exact (hw _).le) hprod.ge
  have hrow (k) : f k = w k + (if k = i then u-w i else 0) +
      (if k = j then a-w j else 0) := by
    by_cases h : k = i
    · subst k
      simp [f,hij]
    by_cases h' : k = j
    · subst k
      simp [f,h]
    simp [f,h,h']
  simp_rw [hrow,sum_sub_distrib,sum_add_distrib] at hs
  simp at hs
  have ha : a*u = w i*w j := div_mul_cancel₀ _ hu.ne'
  linarith only [ha,mul_le_mul_of_nonneg_right hs hu.le]

end Crossing.MetricOT
end
