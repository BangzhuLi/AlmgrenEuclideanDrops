module

public import Frontier.QuadraticWeakTest

@[expose] public section

/-! Local weak estimates with a quadratic cost glue on a finite open
cover without multiplying the quadratic term by the overlap number. -/
open Set Filter MeasureTheory MeasureTheory.Measure Metric
open scoped Topology ENNReal ContDiff Manifold
noncomputable section
namespace Crossing.Contact

variable {n : ℕ} {Z : Model.X n → Model.X n} {B : ℝ}
  {f : Model.X n → ℝ} {v w : Model.X n}

theorem weak_pairing_integrable (hz : Measurable Z)
    (hb : ∀ᵐ y ∂volume, ‖Z y‖ ≤ B) (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f)
    (v : Model.X n) (hw : ‖w‖ ≤ 1) :
    Integrable (fun y => fderiv ℝ f y v * inner ℝ (Z y) w) volume := by
  have hi : Integrable (fun y => fderiv ℝ f y v) volume :=
    ((hf.continuous_fderiv one_ne_zero).clm_apply continuous_const).integrable_of_hasCompactSupport
      (hc.fderiv_apply ℝ v)
  have hm : Measurable (fun y => inner ℝ (Z y) w) :=
    (show Continuous (fun z : Model.X n => inner ℝ z w) from
      continuous_id.inner continuous_const).measurable.comp hz
  refine (hi.norm.mul_const B).mono' (hi.1.mul hm.aestronglyMeasurable) ?_
  filter_upwards [hb] with y hy
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left ((norm_inner_le_norm (𝕜 := ℝ) _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) hw).trans hy)) (norm_nonneg _)

private theorem weak_square_integrable (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) :
    Integrable (fun y => f y ^ 2) volume :=
  (hf.continuous.pow 2).integrable_of_hasCompactSupport (by
    simp_rw [sq]
    exact hc.mul_right)

theorem QuadraticWeakTest.of_finite_cover {ι : Type*} [Fintype ι]
    {V : Set (Model.X n)} {U : ι → Set (Model.X n)} {d : ι → ℝ}
    (hz : Measurable Z) (hb : ∀ᵐ y ∂volume, ‖Z y‖ ≤ B)
    (ho : ∀ i, IsOpen (U i)) (hc : V ⊆ ⋃ i, U i)
    (ht : ∀ i, QuadraticWeakTest (U i) Z (d i)) :
    QuadraticWeakTest V Z (∑ i, d i) := by
  classical
  intro f hf hcf hs h1 v w hv hw
  obtain ⟨p,hp⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, Model.X n)
    (isClosed_tsupport f) U ho (hs.trans hc)
  let g := fun (i : ι) (y : Model.X n) => p i y * f y
  have hg (i : ι) : ContDiff ℝ 1 (g i) := by
    have h : ContDiff ℝ ∞ (p i) := contMDiff_iff_contDiff.mp (p i).contMDiff
    exact (h.of_le (by simp)).mul hf
  have hk (i : ι) : HasCompactSupport (g i) := hcf.mul_left
  have hu (i : ι) : tsupport (g i) ⊆ U i := by
    refine Subset.trans ?_ (hp i)
    apply closure_mono
    exact fun y hy h => hy (by simp [g,h])
  have hgle (i : ι) (y) : |g i y| ≤ 1 := by
    rw [show g i y = p i y * f y from rfl,abs_mul,abs_of_nonneg (p.nonneg i y)]
    exact (mul_le_of_le_one_right (p.nonneg i y) (h1 y)).trans (p.le_one i y)
  have hsum : (fun y => ∑ i, g i y) = f := by
    ext y
    unfold g
    rw [← Finset.sum_mul]
    by_cases hy : f y = 0
    · simp [hy]
    have hh : ∑ i, p i y = 1 := by
      simpa only [finsum_eq_sum_of_fintype] using
        p.sum_eq_one (subset_tsupport f (show y ∈ Function.support f from hy))
    rw [hh,one_mul]
  have hsq (y) : ∑ i, g i y ^ 2 ≤ f y ^ 2 := by
    have hpart : ∑ i, p i y ≤ 1 := by
      simpa only [finsum_eq_sum_of_fintype] using p.sum_le_one y
    refine le_trans (b := ∑ i, p i y * f y ^ 2) (Finset.sum_le_sum fun i _ => ?_) ?_
    · unfold g
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (by
        rw [sq]
        exact mul_le_of_le_one_right (p.nonneg i y) (p.le_one i y)) (sq_nonneg _)
    · rw [← Finset.sum_mul]
      exact mul_le_of_le_one_left (sq_nonneg _) hpart
  have heq : (fun y => fderiv ℝ f y v * inner ℝ (Z y) w) =
      fun y => ∑ i, fderiv ℝ (g i) y v * inner ℝ (Z y) w := by
    ext y
    rw [← hsum, fderiv_fun_sum (fun i _ => (hg i).differentiable one_ne_zero y),
      _root_.sum_apply,Finset.sum_mul]
  rw [heq,integral_finsetSum _ (fun i _ => weak_pairing_integrable hz hb (hg i) (hk i) v hw)]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
    (fun i _ => ht i (g i) (hg i) (hk i) (hu i) (hgle i) v w hv hw)).trans ?_)
  rw [Finset.sum_add_distrib,← Finset.sum_div]
  refine add_le_add le_rfl (div_le_div_of_nonneg_right ?_ (by norm_num))
  have hi (i : ι) (_ : i ∈ Finset.univ) := weak_square_integrable (hg i) (hk i)
  rw [← integral_finsetSum _ hi]
  exact integral_mono (integrable_finsetSum _ hi) (weak_square_integrable hf hcf) hsq

#print axioms QuadraticWeakTest.of_finite_cover

end Crossing.Contact
end
