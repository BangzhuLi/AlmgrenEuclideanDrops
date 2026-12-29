module

public import Frontier.WeakSaturation
public import Frontier.MixedApproximation
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section
open Set MeasureTheory MeasureTheory.Measure Filter Metric
open scoped Topology ENNReal ContDiff
noncomputable section
namespace Crossing.Contact


variable {n : ℕ} {E U V : Set (Model.X n)} {Z : Model.X n → Model.X n}
    {e f : Model.X n → ℝ} {b d D B r : ℝ} {v w : Model.X n}


private theorem basis_bound (a : OrthonormalBasis (Fin n) ℝ (Model.X n))
    {A : Model.X n →L[ℝ] Model.X n} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ i j, |inner ℝ (A (a i)) (a j)| ≤ r) : ‖A‖ ≤ n * (n*r) := by
  have hA (i) : ‖A (a i)‖ ≤ n*r := by
    calc
      _ = ‖∑ j, (a.repr (A (a i))) j • a j‖ := by rw [a.sum_repr]
      _ ≤ ∑ j, ‖(a.repr (A (a i))) j • a j‖ := norm_sum_le _ _
      _ ≤ ∑ _j : Fin n, r := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [norm_smul,a.norm_eq_one,mul_one,OrthonormalBasis.repr_apply_apply,
          Real.norm_eq_abs,real_inner_comm]
        exact h i j
      _ = _ := by simp
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  calc
    _ = ‖∑ i, (a.repr x) i • A (a i)‖ := by
      conv_lhs => rw [← a.sum_repr x,_root_.map_sum]
      simp only [_root_.map_smul]
    _ ≤ ∑ i, ‖(a.repr x) i • A (a i)‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin n, ‖x‖ * (n*r) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [norm_smul,OrthonormalBasis.repr_apply_apply]
      have hi : ‖inner ℝ (a i) x‖ ≤ ‖x‖ := by
        simpa only [a.norm_eq_one,one_mul] using norm_inner_le_norm (𝕜 := ℝ) (a i) x
      exact mul_le_mul hi (hA i) (norm_nonneg _) (norm_nonneg _)
    _ = _ := by simp; ring

private theorem mixed_basis_bound (a : OrthonormalBasis (Fin n) ℝ (Model.X n))
    (A : Model.X n →L[ℝ] Model.X n) :
    min (‖A‖^2) ‖A‖ ≤ ((n:ℝ)^4+n^2) *
      ∑ i, ∑ j, min ((inner ℝ (A (a i)) (a j))^2) |inner ℝ (A (a i)) (a j)| := by
  let F := fun i j => inner ℝ (A (a i)) (a j)
  let H := fun i j => min ((F i j)^2) |F i j|
  let Q := ∑ i, ∑ j, H i j
  have hp (i j) : 0 ≤ H i j := le_min (sq_nonneg _) (abs_nonneg _)
  have hs (i j) : H i j ≤ Q :=
    (Finset.single_le_sum (f := H i) (fun k _ => hp i k) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun i => ∑ j, H i j)
        (fun i _ => Finset.sum_nonneg (fun j _ => hp i j)) (Finset.mem_univ i))
  have hQ : 0 ≤ Q := Finset.sum_nonneg fun i _ => Finset.sum_nonneg (fun j _ => hp i j)
  change _ ≤ ((n:ℝ)^4+n^2)*Q
  rcases le_total Q 1 with h | h
  · have he (i j) : |F i j| ≤ Real.sqrt Q := by
      apply Real.le_sqrt_of_sq_le
      rw [sq_abs]
      rcases min_le_iff.mp (hs i j) with h' | h'
      · exact h'
      · nlinarith [sq_abs (F i j),abs_nonneg (F i j)]
    refine (min_le_left _ _).trans (le_trans
      (pow_le_pow_left₀ (norm_nonneg _) (basis_bound a (Real.sqrt_nonneg Q) he) 2) ?_)
    rw [mul_pow,mul_pow,Real.sq_sqrt hQ]
    linarith only [show 0 ≤ (n:ℝ)^2*Q by positivity]
  · have he (i j) : |F i j| ≤ Q := by
      rcases min_le_iff.mp (hs i j) with h' | h'
      · nlinarith [sq_abs (F i j)]
      · exact h'
    exact (min_le_right _ _).trans ((basis_bound a hQ he).trans
      (by linarith only [show 0 ≤ (n:ℝ)^4*Q by positivity]))

/-- One explicit admissible dimension factor. It is not optimized. -/
def weakMixedFactor (n : ℕ) : ℝ := ((n:ℝ)^4+n^2) * n^2 * 4

/-- The quadratic weak estimate bounds the mixed operator-norm
energy of a smooth field, by testing only against a finite frame. -/
theorem weak_mixedSlope_budget (h : QuadraticWeakTest U Z d)
    (hz : ContDiff ℝ 2 Z) {χ : Model.X n → ℝ} (hχ : ContDiff ℝ 1 χ)
    (hc : HasCompactSupport χ) (hs : tsupport χ ⊆ U)
    (h01 : ∀ x, χ x ∈ Icc 0 1) (hV : ∀ x ∈ V, χ x = 1)
    (hb : Bornology.IsBounded V) (hm : MeasurableSet V) :
    (∫ x in V, mixedSlope Z x) ≤ weakMixedFactor n * d := by
  let a := EuclideanSpace.basisFun (Fin n) ℝ
  let T := fun i j x => inner ℝ (fderiv ℝ Z x (a i)) (a j)
  let G := fun i j x => min ((T i j x)^2) |T i j x|
  let Q := fun x => ∑ i, ∑ j, G i j x
  let c := (n:ℝ)^4+n^2
  have hi (i j) : IntegrableOn (G i j) V volume := by
    have ht : Continuous (T i j) :=
      ((hz.continuous_fderiv (by norm_num)).clm_apply continuous_const).inner continuous_const
    exact (((ht.pow 2).min ht.abs).continuousOn.integrableOn_compact hb.isCompact_closure).mono_set
      subset_closure
  have hj (i) : IntegrableOn (fun x => ∑ j, G i j x) V volume :=
    integrable_finsetSum _ fun j _ => hi i j
  have hQ : IntegrableOn Q V volume := integrable_finsetSum _ fun i _ => hj i
  have hZ : IntegrableOn (mixedSlope Z) V volume :=
    ((mixedSlope_continuous (hz.of_le (by norm_num))).continuousOn.integrableOn_compact
      hb.isCompact_closure).mono_set subset_closure
  have he (i j) : (∫ x in V, G i j x) ≤ 4*d :=
    weak_entry_budget h hz hχ hc hs h01 hV hb hm (a.norm_eq_one i).le (a.norm_eq_one j).le
  have hbound : (∫ x in V, Q x) ≤ (n:ℝ)^2 * (4*d) := by
    unfold Q
    rw [integral_finsetSum _ (fun i _ => hj i)]
    calc
      _ ≤ ∑ _i : Fin n, ∑ _j : Fin n, 4*d := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [integral_finsetSum _ (fun j _ => hi i j)]
        exact Finset.sum_le_sum fun j _ => he i j
      _ = _ := by simp; ring
  have hcost : (∫ x in V, mixedSlope Z x) ≤ ∫ x in V, c*Q x :=
    integral_mono hZ (hQ.const_mul c) (fun x => mixed_basis_bound a (fderiv ℝ Z x))
  rw [integral_const_mul] at hcost
  refine hcost.trans ((mul_le_mul_of_nonneg_left hbound (by unfold c; positivity)).trans_eq ?_)
  unfold c weakMixedFactor
  ring


end Crossing.Contact
end
