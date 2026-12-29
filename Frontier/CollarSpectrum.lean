module

public import Frontier.MovingInverse

@[expose] public section

/-! A relative two-sided spectral error. This is uniform in the
conditioning of the matrix G. -/
open Finset
noncomputable section
namespace Crossing.MetricOT
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {G H U N D S R A : Module.End ℝ X} {t e : ℝ}

def relativeExcess (e : ℝ) : ℝ := 2 * Real.sqrt e + e

theorem relativeExcess_nonneg (he : 0 ≤ e) : 0 ≤ relativeExcess e := by
  unfold relativeExcess
  positivity

theorem eigenvalue_relative_bound {w : ℝ} (hw : 0 ≤ w)
    (h : (Real.sqrt w - 1)^2 ≤ e) :
    |w-1| ≤ relativeExcess e := by
  have h₁ := Real.sqrt_le_sqrt h
  rw [Real.sqrt_sq_eq_abs] at h₁
  have hx := abs_le.mp h₁
  unfold relativeExcess
  rw [abs_le]
  constructor <;> linarith only [h,hx.1,hx.2,sq_nonneg (Real.sqrt w - 1),Real.sq_sqrt hw]

theorem relative_frame {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ X)
    (eig : ι → ℝ) (hA : A.IsSymmetric) (he : ∀ i, A (b i) = eig i • b i)
    (ht : 0 ≤ t) (hcut : ∀ i, |eig i - 1| ≤ t) (x : X) :
    ‖A x - x‖ ≤ t * ‖x‖ := by
  let y := A x - x
  have hy (i : ι) : inner ℝ y (b i) = (eig i - 1) * inner ℝ (b i) x := by
    unfold y
    rw [inner_sub_left,hA,he,real_inner_smul_right,real_inner_comm x (b i),sub_mul,one_mul]
  change ‖y‖ ≤ _
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,
    ← b.sum_inner_mul_inner y y,← b.sum_inner_mul_inner x x,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [real_inner_comm y (b i),hy,real_inner_comm (b i) x]
  have hh := pow_le_pow_left₀ (abs_nonneg _) (hcut i) 2
  rw [sq_abs] at hh
  nlinarith only [mul_le_mul_of_nonneg_right hh (sq_nonneg (inner ℝ (b i) x))]

theorem SpectralPair.relative_error (hsp : SpectralPair G H U)
    (hgn : G * N = U) (hle : LinearMap.trace ℝ X N - Module.finrank ℝ X ≤ e) :
    0 ≤ e ∧ ∀ v, let w := N v - v
      |inner ℝ (U v) v - inner ℝ (G v) v| ≤ relativeExcess e * inner ℝ (G v) v ∧
      inner ℝ (G w) w ≤ relativeExcess e ^ 2 * inner ℝ (G v) v := by
  obtain ⟨S,R,N',b,w,hs,_,hsg,hsr,hrs,_,_,_,hgn',_,_,_,_,hA,_,_,_,hi,hw,hp,_⟩ := hsp
  have hsUnit : IsUnit S := ⟨⟨S,R,hsr,hrs⟩,rfl⟩
  have hgUnit : IsUnit G := hsg ▸ hsUnit.mul hsUnit
  have hn : N' = N := hgUnit.mul_left_cancel (hgn'.trans hgn.symm)
  subst N'
  let A := S * N * R
  let eig := fun i => (w i)⁻¹
  have heig : ∀ i, 0 < eig i := fun i => inv_pos.mpr (hw i)
  have hprod : (∏ i, eig i) = 1 := by
    unfold eig
    rw [Finset.prod_inv_distrib,hp,inv_one]
  have htr : LinearMap.trace ℝ X N = ∑ i, eig i := by
    rw [← trace_change hrs N,LinearMap.trace_eq_matrix_trace ℝ b.toBasis]
    simp only [Matrix.trace,Matrix.diag_apply,LinearMap.toMatrix_apply,b.coe_toBasis,
      b.coe_toBasis_repr_apply,b.repr_apply_apply,hi,real_inner_smul_right,b.inner_eq_one,
      mul_one,eig]
  have hroot := root_excess_le eig (fun i => (heig i).le) hprod.ge
  rw [Fintype.card_fin,← htr] at hroot
  have hsum := hroot.trans hle
  have he : 0 ≤ e := (Finset.sum_nonneg (fun _ _ => sq_nonneg _)).trans hsum
  have hcut (i) : |eig i - 1| ≤ relativeExcess e :=
    eigenvalue_relative_bound (heig i).le
      ((Finset.single_le_sum (f := fun j => (Real.sqrt (eig j) - 1)^2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans hsum)
  have hact (v : X) : A (S v) = S (N v) := by
    have h := LinearMap.congr_fun hrs v
    rw [Module.End.mul_apply, Module.End.one_apply] at h
    unfold A
    rw [Module.End.mul_apply,Module.End.mul_apply,h]
  have hmetric (v : X) : ‖S v‖^2 = inner ℝ (G v) v := by
    rw [← hsg,Module.End.mul_apply,hs,real_inner_self_eq_norm_sq]
  refine ⟨he,fun v => ?_⟩
  have hf : inner ℝ (A (S v)) (S v) = inner ℝ (U v) v := by
    rw [hact,← hgn,Module.End.mul_apply,← hsg,Module.End.mul_apply,hs (S (N v)) v]
  have hh := relative_frame b eig hA hi (relativeExcess_nonneg he) hcut (S v)
  constructor
  · rw [← hf,← hmetric,← real_inner_self_eq_norm_sq,← inner_sub_left]
    refine (abs_real_inner_le_norm _ _).trans
      ((mul_le_mul_of_nonneg_right hh (norm_nonneg _)).trans_eq ?_)
    rw [real_inner_self_eq_norm_sq,sq,mul_assoc]
  · rw [← hmetric,← hmetric,map_sub,← hact,← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hh 2

end Crossing.MetricOT
end
