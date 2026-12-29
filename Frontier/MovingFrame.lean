module

public import Frontier.RootExcess
public import Frontier.Bridge

@[expose] public section

/-! A directional estimate for the inverse transport derivative.
All spectral computations concern S N S⁻¹, which is symmetric in
the Euclidean metric. The final estimate is on N itself. -/
open Finset
noncomputable section
namespace Crossing.MetricOT
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {G H U N D S R A : Module.End ℝ X} {ρ : ℝ}

/-- Parseval converts a scalar estimate on each eigenvalue to a
quadratic form inequality with the same constant. -/
theorem root_frame_bound {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ X)
    (eig : ι → ℝ) (hA : A.IsSymmetric) (he : ∀ i, A (b i) = eig i • b i)
    {e t : ℝ} (hcut : ∀ i, (eig i - t^2)^2 ≤ 16 * e * eig i) (x : X) :
    ‖A x - t^2 • x‖^2 ≤ 16 * e * inner ℝ (A x) x := by
  let y := A x - t^2 • x
  have ha (i : ι) : inner ℝ (A x) (b i) = eig i * inner ℝ (b i) x := by
    rw [hA, he, real_inner_smul_right, real_inner_comm x (b i)]
  have hy (i : ι) : inner ℝ y (b i) = (eig i - t^2) * inner ℝ (b i) x := by
    unfold y
    rw [inner_sub_left, ha, real_inner_smul_left, real_inner_comm x (b i), sub_mul]
  change ‖y‖^2 ≤ _
  rw [← real_inner_self_eq_norm_sq, ← b.sum_inner_mul_inner y y,
    ← b.sum_inner_mul_inner (A x) x, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [real_inner_comm y (b i), hy, ha]
  nlinarith only [mul_le_mul_of_nonneg_right (hcut i) (sq_nonneg (inner ℝ (b i) x))]

/-- Bound in the square-root metric. The reciprocal spectrum of the
actual forward transport is used, so the trace is that of N. -/
theorem SpectralPair.root_bound (hsp : SpectralPair G H U)
    (hgn : G * N = U) :
    let e := LinearMap.trace ℝ X N - Module.finrank ℝ X
    let t := max 0 (1 - Real.sqrt e)
    0 ≤ e ∧ (∀ v, 0 ≤ inner ℝ (U v) v) ∧
    ∀ v, inner ℝ (G (N v - t^2 • v)) (N v - t^2 • v) ≤
      16 * e * inner ℝ (U v) v := by
  intro e t
  obtain ⟨S,R,N',b,w,hs,_,hsg,hsr,hrs,_,_,_,hgn',_,_,_,_,hA,_,hpos,_,hi,hw,hp,_⟩ := hsp
  have hsUnit : IsUnit S := ⟨⟨S,R,hsr,hrs⟩,rfl⟩
  have hgUnit : IsUnit G := hsg ▸ hsUnit.mul hsUnit
  have hn : N' = N := hgUnit.mul_left_cancel (hgn'.trans hgn.symm)
  subst N'
  let A := S * N * R
  let eig := fun i => (w i)⁻¹
  have heig : ∀ i, 0 < eig i := fun i => inv_pos.mpr (hw i)
  have hprod : (∏ i, eig i) = 1 := by
    unfold eig
    rw [Finset.prod_inv_distrib, hp, inv_one]
  have htr : LinearMap.trace ℝ X N = ∑ i, eig i := by
    rw [← trace_change hrs N, LinearMap.trace_eq_matrix_trace ℝ b.toBasis]
    simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply, b.coe_toBasis,
      b.coe_toBasis_repr_apply, b.repr_apply_apply, hi, real_inner_smul_right, b.inner_eq_one,
      mul_one, eig]
  have hex : (∑ i, eig i) - (Fintype.card (Fin (Module.finrank ℝ X)) : ℝ) = e := by
    rw [Fintype.card_fin, ← htr]
  have hroot := root_excess eig heig hprod
  dsimp only at hroot
  rw [hex] at hroot
  obtain ⟨he,_,_,_,_,hcut⟩ := hroot
  have hact (v : X) : A (S v) = S (N v) := by
    have h := LinearMap.congr_fun hrs v
    rw [Module.End.mul_apply, Module.End.one_apply] at h
    unfold A
    rw [Module.End.mul_apply, Module.End.mul_apply, h]
  have hmetric (v : X) : ‖S v‖^2 = inner ℝ (G v) v := by
    rw [← hsg, Module.End.mul_apply, hs, real_inner_self_eq_norm_sq]
  have hform (v : X) : inner ℝ (A (S v)) (S v) = inner ℝ (U v) v := by
    rw [hact, ← hgn, Module.End.mul_apply, ← hsg, Module.End.mul_apply, hs (S (N v)) v]
  refine ⟨he,?_,?_⟩
  · intro v
    rw [← hform]
    by_cases hv : S v = 0
    · simp [hv]
    exact (hpos _ hv).le
  · intro v
    rw [← hmetric, map_sub, map_smul, ← hact, ← hform]
    exact root_frame_bound b eig hA hi hcut (S v)

/-- A uniform coercivity estimate on G suffices. This form separates
the metric input from the determinant-one trace argument. -/
theorem SpectralPair.moving_metric_form (hsp : SpectralPair G H U) (hgn : G * N = U)
    (hρ : 0 ≤ ρ) (hcoer : ∀ x, ‖x‖^2 ≤ ρ * inner ℝ (G x) x) :
    let e := LinearMap.trace ℝ X N - Module.finrank ℝ X
    0 ≤ e ∧ (∀ v, 0 ≤ inner ℝ (U v) v) ∧
    ∀ v, ‖(N - 1) v‖ ≤
      4 * Real.sqrt (ρ * e * inner ℝ (U v) v) + 2 * Real.sqrt e * ‖v‖ := by
  intro e
  let t := max 0 (1 - Real.sqrt e)
  obtain ⟨he,hu,hroot⟩ := hsp.root_bound hgn
  obtain ⟨ht0,ht1,ht⟩ := root_cut_bounds e
  refine ⟨he,hu,?_⟩
  intro v
  have hsq : ‖N v - t^2 • v‖^2 ≤ (4:ℝ)^2 * (ρ * e * inner ℝ (U v) v) := by
    refine (hcoer _).trans ((mul_le_mul_of_nonneg_left (hroot v) hρ).trans_eq ?_)
    ring
  have ha := Real.le_sqrt_of_sq_le hsq
  rw [Real.sqrt_mul (sq_nonneg (4:ℝ)), Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 4)] at ha
  have hb : ‖(1-t^2) • v‖ ≤ 2 * Real.sqrt e * ‖v‖ := by
    rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr (pow_le_one₀ ht0 ht1))]
    exact mul_le_mul_of_nonneg_right ht (norm_nonneg _)
  have hid : (N-1) v = (N v - t^2 • v) - (1-t^2) • v := by
    rw [LinearMap.sub_apply, Module.End.one_apply, sub_smul, one_smul]
    abel
  rw [hid]
  exact (norm_sub_le _ _).trans (add_le_add ha hb)

variable [FiniteDimensional ℝ X]

/-- Every left inverse D of G obeys D = R² for the inverse square root
from the spectral certificate. Its operator norm controls the original
metric with one power of ρ. -/
theorem SpectralPair.inverse_coercive (hsp : SpectralPair G H U) (hD : D * G = 1)
    (hρ : ‖LinearMap.toContinuousLinearMap D‖ ≤ ρ) (x : X) :
    ‖x‖^2 ≤ ρ * inner ℝ (G x) x := by
  obtain ⟨S,R,_,_,_,hs,_,hsg,hsr,hrs,hr,_⟩ := hsp
  have hgrr : G * (R * R) = 1 := by
    rw [← hsg, mul_assoc, ← mul_assoc S R, hsr, one_mul, hsr]
  have hrr : R * R = D := by
    calc
      _ = D * (G * (R * R)) := by rw [← mul_assoc, hD, one_mul]
      _ = D := by rw [hgrr,mul_one]
  let y := S x
  have hy : R y = x := LinearMap.congr_fun hrs x
  have hsx : ‖y‖^2 = inner ℝ (G x) x := by
    rw [← hsg, Module.End.mul_apply, hs, real_inner_self_eq_norm_sq]
  have hdy : ‖D y‖ ≤ ρ * ‖y‖ :=
    ((LinearMap.toContinuousLinearMap D).le_opNorm y).trans
      (mul_le_mul_of_nonneg_right hρ (norm_nonneg _))
  calc
    ‖x‖^2 = inner ℝ (D y) y := by
      rw [← hrr, Module.End.mul_apply, hr, hy, real_inner_self_eq_norm_sq]
    _ ≤ ‖D y‖ * ‖y‖ := real_inner_le_norm _ _
    _ ≤ ρ * ‖y‖ * ‖y‖ := mul_le_mul_of_nonneg_right hdy (norm_nonneg _)
    _ = ρ * inner ℝ (G x) x := by rw [mul_assoc, ← sq, hsx]

/-- Operator-norm formulation with the actual inverse derivative N = D U. -/
theorem SpectralPair.moving_metric (hsp : SpectralPair G H U) (hD : D * G = 1)
    (hρ : ‖LinearMap.toContinuousLinearMap D‖ ≤ ρ) :
    let N := D * U
    let e := LinearMap.trace ℝ X N - Module.finrank ℝ X
    0 ≤ e ∧ (∀ v, 0 ≤ inner ℝ (U v) v) ∧
    ∀ v, ‖(N - 1) v‖ ≤
      4 * Real.sqrt (ρ * e * inner ℝ (U v) v) + 2 * Real.sqrt e * ‖v‖ := by
  have hgn : G * (D * U) = U := by
    obtain ⟨_,_,N,_,_,_,_,_,_,_,_,_,_,hn,_⟩ := hsp
    rw [← hn, ← mul_assoc D, hD, one_mul]
  exact hsp.moving_metric_form hgn ((norm_nonneg _).trans hρ) (hsp.inverse_coercive hD hρ)

end Crossing.MetricOT
end
