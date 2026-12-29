module

public import Frontier.SlopeBound

@[expose] public section

/-! A common constant for all test functions on one bounded slope ball. -/
open Set Filter MeasureTheory Metric LiMath.Analysis
open MeasureTheory.Measure
open scoped Topology ContDiff NNReal ENNReal
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian Crossing.Alex
variable {n : ℕ} {K E : Set (Model.X n)} {p T q V : Model.X n → Model.X n}
  {φ Φ ψ β J g : Model.X n → ℝ} {H U : Model.X n → Model.X n →L[ℝ] Model.X n}
  {B R L : ℝ≥0} {C A M : ℝ}

variable {χ : Model.X n → ℝ} {P : Model.X n × Model.X n → Model.X n}
  {D Q : Model.X n →L[ℝ] Model.X n} {y z x e : Model.X n}
  {b s d : ℝ}

structure SlopeControl (n : ℕ) (B : ℝ≥0) (b s C : ℝ) : Prop where
  pos : 0 < C
  cost : (n : ℝ) * ((B : ℝ) + s) * W b ^ 3 ≤ C
  margin : ∀ z : Model.X n, ‖z‖ ≤ b → 1 ≤ C * (1 - ‖normal z‖)

theorem exists_slope_control (n : ℕ) (B : ℝ≥0) (hb : 0 ≤ b) (s : ℝ) :
    ∃ C, SlopeControl n B b s C := by
  obtain ⟨a,ha,h⟩ := uniform_normal_margin n hb
  refine ⟨max a⁻¹ ((n : ℝ) * ((B : ℝ) + s) * W b ^ 3),
    (inv_pos.mpr ha).trans_le (le_max_left _ _),le_max_right _ _,?_⟩
  intro z hz
  have hm : a ≤ 1 - ‖normal z‖ := by linarith only [h z hz]
  exact (inv_mul_cancel₀ ha.ne').ge.trans (mul_le_mul (le_max_left _ _) hm ha.le
    ((inv_pos.mpr ha).le.trans (le_max_left _ _)))

theorem SlopeControl.smooth_pair (h : SlopeControl n B b s C)
    (hc : SlopeCut χ b s) (hm : 0 < M)
    (hP : ContDiff ℝ 1 P) (hp : ∀ a, ‖P a‖ ≤ M) (hp' : ∀ a, ‖fderiv ℝ P a‖ ≤ M)
    (he : Bornology.IsBounded E) (hf : Model.finitePerimeter E)
    (hT : ContDiff ℝ 1 T) (ht : LipschitzWith B T) (hq : ContDiff ℝ 1 q)
    (hs : ∀ y, (fderiv ℝ q y).toLinearMap.IsSymmetric)
    (hu : ∀ y v, 0 ≤ inner ℝ (fderiv ℝ q y v) v) :
    CompensatedPair (volume.restrict E) (Model.perimeter E).toReal (C * M) ((n : ℝ) * M)
      (fun y => inverseCost (q y) (fderiv ℝ q y))
      (fun y => slopeDiv χ P y (q y) (T (q y)) (fderiv ℝ T (q y)) (fderiv ℝ q y)) := by
  let V := fun y => χ (q y) • P (T (q y),y)
  have hV : ContDiff ℝ 1 V := (hc.smooth.comp hq).smul
    (hP.comp ((hT.comp hq).prodMk contDiff_id))
  have hv : traceDiv V =
      fun y => slopeDiv χ P y (q y) (T (q y)) (fderiv ℝ T (q y)) (fderiv ℝ q y) :=
    funext (slopeDiv_eq hc.smooth hP hT hq)
  rw [← hv]
  refine slope_test_pair he hf hq hV (mul_pos h.pos hm) ?_ ?_
  · intro y
    have hn : 0 ≤ 1 - ‖normal (q y)‖ := sub_nonneg.mpr (norm_normal_lt_one _).le
    by_cases hz : ‖q y‖ ≤ b
    · unfold V
      rw [norm_smul,Real.norm_eq_abs,mul_right_comm C]
      exact (mul_le_mul (hc.val _) (hp _) (norm_nonneg _) zero_le_one).trans
        (mul_le_mul_of_nonneg_right (h.margin _ hz) hm.le)
    · unfold V
      rw [(hc.supp _ (lt_of_not_ge hz)).1,zero_smul,norm_zero]
      exact mul_nonneg (mul_pos h.pos hm).le hn
  · intro y
    rw [hv]
    exact (slopeDiv_bound hc hm.le hp hp' (norm_fderiv_le_of_lipschitz ℝ ht) (hs y) (hu y)).trans
      (add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h.cost hm.le)
        (inverse_cost_positive (hs y) (hu y))) le_rfl)

end Crossing.Contact
end
