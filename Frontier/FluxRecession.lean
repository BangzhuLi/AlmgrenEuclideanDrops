import Frontier.SmoothFluxBound

/-! The uniform error term in a trace bound disappears in every
positive semidefinite slope direction by positive homogeneity. -/
open Set Filter MeasureTheory LiMath.Analysis
open scoped Topology
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian
variable {n : ℕ} {F : Model.X n × Model.X n → Model.X n} {C A B : ℝ}

theorem slopeTrace_smul (F : Model.X n × Model.X n → Model.X n)
    (z y : Model.X n) (Q : Model.X n →L[ℝ] Model.X n) (t : ℝ) :
    slopeTrace F z y (t • Q) = t * slopeTrace F z y Q := by
  let D := fderiv ℝ F (z,y)
  have he : D.comp ((t • Q).prod 0) = t • D.comp (Q.prod 0) := by
    apply ContinuousLinearMap.ext
    intro v
    change D (t • Q v, (0 : Model.X n)) = t • D (Q v, 0)
    rw [← map_smul D,Prod.smul_mk,smul_zero]
  unfold slopeTrace
  rw [he,ContinuousLinearMap.toLinearMap_smul,map_smul,smul_eq_mul]

theorem FluxTest.of_affine_estimate (hf : ContDiff ℝ 1 F)
    (hb : ∀ t, ‖F t‖ ≤ B)
    (he : ∀ z y (Q : Model.X n →L[ℝ] Model.X n), Q.toLinearMap.IsSymmetric →
      (∀ v, 0 ≤ inner ℝ (Q v) v) → |fluxTrace F z y Q| ≤ C * inverseCost z Q + A) :
    FluxTest F C A B := by
  have h₀ (z y) : |fluxTrace F z y 0| ≤ A := by
    have h := he z y 0 (by intro _ _;simp) (by intro;simp)
    simpa only [show inverseCost z 0 = 0 by simp [inverseCost],mul_zero,zero_add] using h
  refine ⟨hf,hb,h₀,?_⟩
  intro z y Q hs hp
  by_contra! hh
  let gap := |slopeTrace F z y Q| - C * inverseCost z Q
  have hg : 0 < gap := sub_pos.mpr hh
  have hA := (abs_nonneg _).trans (h₀ z y)
  let t := (2*A+1)/gap
  have ht : 0 < t := by unfold t;positivity
  have ht' : t*(|slopeTrace F z y Q| - C * inverseCost z Q) = 2*A+1 :=
    div_mul_cancel₀ _ hg.ne'
  have hsym : (t • Q).toLinearMap.IsSymmetric := by
    intro x w
    change inner ℝ (t • Q x) w = inner ℝ x (t • Q w)
    rw [real_inner_smul_left,real_inner_smul_right,
      show inner ℝ (Q x) w = inner ℝ x (Q w) from hs x w]
  have hpos (v) : 0 ≤ inner ℝ ((t • Q) v) v := by
    change 0 ≤ inner ℝ (t • Q v) v
    rw [real_inner_smul_left]
    exact mul_nonneg ht.le (hp v)
  have hcost : inverseCost z (t • Q) = t * inverseCost z Q := by
    unfold inverseCost
    rw [ContinuousLinearMap.toLinearMap_smul,mul_smul_comm,map_smul,smul_eq_mul]
  have h := he z y (t • Q) hsym hpos
  have hle := (abs_sub (fluxTrace F z y (t • Q)) (fluxTrace F z y 0)).trans
    (add_le_add h (h₀ z y))
  rw [fluxTrace_split F z y (t • Q),add_sub_cancel_right,slopeTrace_smul,
    abs_mul,abs_of_pos ht,hcost] at hle
  linarith only [ht',hle]

end Crossing.Contact
end
