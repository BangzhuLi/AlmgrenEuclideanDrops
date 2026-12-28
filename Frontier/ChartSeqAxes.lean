import Frontier.GraphHolder

/-! A family of functions can be treated on one normed product.
The real coordinate labels disjoint slices and is locally constant
in the formula for the lifted function near each integer. This lets
the existing single-domain power estimates choose one pair of constants
for every member of the family. -/
open Set Filter Metric MeasureTheory LiMath.Analysis
open scoped Topology ContDiff NNReal ENNReal
noncomputable section
namespace Crossing.Contact

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] {D : Set X} {V : ℕ → X → Y}
  {j : ℕ} {x : X} {r C : ℝ} {k : ℕ}

def chartSequenceDomain (D : Set X) : Set (ℝ × X) :=
  {z | ∃ j : ℕ, ∃ x ∈ D, z = ((j : ℝ),x)}

def chartSequenceLift (V : ℕ → X → Y) (z : ℝ × X) : Y :=
  V ⌊z.1 + 1/2⌋₊ z.2

omit [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] in
theorem chartSequenceLift_eq {t : ℝ} (ht : |t - j| < 1/2) :
    chartSequenceLift V (t,x) = V j x := by
  have he : ⌊t + 1/2⌋₊ = j := Nat.floor_eq_iff (by
    linarith only [(abs_lt.mp ht).1,Nat.cast_nonneg (α := ℝ) j]) |>.mpr
      ⟨by linarith only [(abs_lt.mp ht).1], by linarith only [(abs_lt.mp ht).2]⟩
  simp only [chartSequenceLift,he]

theorem chartSequenceLift_hasFDerivAt (hd : DifferentiableAt ℝ (V j) x) :
    HasFDerivAt (chartSequenceLift V)
      ((fderiv ℝ (V j) x).comp (ContinuousLinearMap.snd ℝ ℝ X)) ((j:ℝ),x) := by
  apply (hd.hasFDerivAt.comp ((j:ℝ),x)
    (ContinuousLinearMap.snd ℝ ℝ X).hasFDerivAt).congr_of_eventuallyEq
  filter_upwards [Metric.ball_mem_nhds ((j:ℝ),x) (by norm_num : (0:ℝ) < 1/2)] with z hz
  apply chartSequenceLift_eq (j := j)
  rw [mem_ball,Prod.dist_eq,max_lt_iff,Real.dist_eq] at hz
  exact hz.1

theorem chartSequenceLift_norm (hd : DifferentiableAt ℝ (V j) x) :
    ‖fderiv ℝ (chartSequenceLift V) ((j:ℝ),x)‖ ≤ ‖fderiv ℝ (V j) x‖ := by
  rw [(chartSequenceLift_hasFDerivAt hd).fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun z => ?_
  exact ((fderiv ℝ (V j) x).le_opNorm z.2).trans
    (mul_le_mul_of_nonneg_left (norm_snd_le z) (norm_nonneg _))

theorem chartSequenceLift_lower {y : X} (hx : DifferentiableAt ℝ (V j) x)
    (hy : DifferentiableAt ℝ (V j) y) :
    ‖fderiv ℝ (V j) x - fderiv ℝ (V j) y‖ ≤
      ‖fderiv ℝ (chartSequenceLift V) ((j:ℝ),x) -
       fderiv ℝ (chartSequenceLift V) ((j:ℝ),y)‖ := by
  rw [(chartSequenceLift_hasFDerivAt hx).fderiv,(chartSequenceLift_hasFDerivAt hy).fderiv]
  let A := (fderiv ℝ (V j) x).comp (ContinuousLinearMap.snd ℝ ℝ X) -
    (fderiv ℝ (V j) y).comp (ContinuousLinearMap.snd ℝ ℝ X)
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun z => ?_
  have h := A.le_opNorm ((0:ℝ),z)
  rw [Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _)] at h
  exact h

theorem chartSequenceLift_affine (ht : 0 < r) (hs : r ≤ 1/4) (A : X →L[ℝ] Y)
    (ha : PowerAffine (V j) x A k C r) :
    PowerAffine (chartSequenceLift V) ((j:ℝ),x)
      (A.comp (ContinuousLinearMap.snd ℝ ℝ X)) k C r := by
  intro w hw
  have hsmall : |(j:ℝ) + w.1 - j| < 1/2 := by
    rw [add_sub_cancel_left,← Real.norm_eq_abs]
    exact ((norm_fst_le w).trans hw).trans_lt
      ((pow_le_of_le_one ht.le (by linarith only [hs]) (by omega : k+3 ≠ 0)).trans_lt
        (by linarith only [hs]))
  change ‖chartSequenceLift V ((j:ℝ) + w.1,x+w.2) -
    chartSequenceLift V ((j:ℝ),x) - A w.2‖ ≤ _
  rw [chartSequenceLift_eq hsmall,chartSequenceLift_eq (j := j) (by norm_num)]
  exact ha _ ((norm_snd_le w).trans hw)

end Crossing.Contact
end