module

public import Frontier.CollarJetBound

@[expose] public section

/-! The actual smooth simultaneous perimeter tests, with a constant
independent of the slope and both smoothing scales. -/
open Set Filter Metric MeasureTheory LiMath.Analysis
open scoped Topology NNReal ENNReal
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian Crossing.Alex
variable {n : ℕ} {K E : Set (Model.X n)} {u p T S V q : Model.X n → Model.X n}
  {φ Φ ψ β J g : Model.X n → ℝ} {H U : Model.X n → Model.X n →L[ℝ] Model.X n}
  {B R L : ℝ≥0} {C M r b a δ c : ℝ} {x y z e : Model.X n}
  {D Q : Model.X n →L[ℝ] Model.X n}

def collarTestScale (B : ℝ≥0) (M : ℝ) := 4 + 2 * ((B:ℝ) + M)

theorem collar_test_pair (he : Bornology.IsBounded E) (hf : Model.finitePerimeter E)
    (hg : ContDiff ℝ 1 g) (hg₀ : ∀ w, ‖g w‖ ≤ 1) (hg₁ : ∀ w, ‖fderiv ℝ g w‖ ≤ 2)
    (hS : ContDiff ℝ 1 S) (hl : LipschitzWith B S)
    (hm : 0 ≤ M) (hamp : ∀ z, ‖S z‖ ≤ M * W z)
    (hq : ContDiff ℝ 1 q) (hs : ∀ y, (fderiv ℝ q y).toLinearMap.IsSymmetric)
    (hu : ∀ y v, 0 ≤ inner ℝ (fderiv ℝ q y v) v) :
    CompensatedPair (volume.restrict E) (Model.perimeter E).toReal (collarTestScale B M) 2
      (fun y => inverseCost (q y) (fderiv ℝ q y))
      (fun y => collarDensity g y (q y) (S (q y)) (fderiv ℝ S (q y)) (fderiv ℝ q y)) := by
  let V := fun v => g (v - collarInverseValue (q v) (S (q v))) • collarField (q v)
  have hV : ContDiff ℝ 1 V :=
    (hg.comp (contDiff_id.sub (((reciprocalW_C1 n).smul hS).comp hq))).smul
      ((collarField_C1 n).comp hq)
  have hv : traceDiv V =
      fun y => collarDensity g y (q y) (S (q y)) (fderiv ℝ S (q y)) (fderiv ℝ q y) :=
    funext (collarDensity_eq hg hS hq)
  rw [← hv]
  have h₂ : 2 ≤ collarTestScale B M := by unfold collarTestScale; linarith [B.coe_nonneg]
  refine slope_test_pair he hf hq hV (lt_of_lt_of_le (by norm_num) h₂) ?_ ?_
  · intro y
    unfold V
    rw [norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hg₀ _)).trans
      ((collarField_bound _).1.trans ((collarField_bound _).2.trans
        (mul_le_mul_of_nonneg_right h₂ (sub_nonneg.mpr (norm_normal_lt_one _).le))))
  · intro y
    rw [hv]
    exact collarDensity_bound (hs y) (hu y) (norm_fderiv_le_of_lipschitz ℝ hl)
      hm (hamp _) hg₀ hg₁

end Crossing.Contact
end
