module

public import Frontier.SlopeControl

@[expose] public section

/-! A compact slope cutoff, flat on a neighbourhood of the specified core. -/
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

theorem exists_slope_cut (n : ℕ) (a : ℝ) :
    ∃ (χ : Model.X n → ℝ) (b s : ℝ), 0 ≤ b ∧ SlopeCut χ b s ∧
      ∀ z, ‖z‖ ≤ a → χ z = 1 ∧ fderiv ℝ χ z = 0 ∧ ‖z‖ ≤ b := by
  let f : ContDiffBump (0 : Model.X n) := ⟨|a|+1,|a|+2,by positivity,by linarith⟩
  have h : ContDiff ℝ 1 f := f.contDiff
  obtain ⟨s,hs⟩ := (f.hasCompactSupport.fderiv ℝ).exists_bound_of_continuous
    (h.continuous_fderiv one_ne_zero)
  refine ⟨f,|a|+2,s,by positivity,⟨h,fun z => ?_,hs,?_⟩,?_⟩
  · rw [abs_of_nonneg f.nonneg]
    exact f.le_one
  · intro z hz
    have hh : (f : Model.X n → ℝ) =ᶠ[𝓝 z] fun _ => 0 := by
      filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds hz)] with x hx
      exact f.zero_of_le_dist (by rw [dist_zero_right]; exact hx.le)
    exact ⟨hh.eq_of_nhds,by rw [hh.fderiv_eq]; simp⟩
  intro z hz
  have ht : ‖z‖ < |a|+1 := lt_of_le_of_lt (hz.trans (le_abs_self _)) (lt_add_one _)
  have hh := f.eventuallyEq_one_of_mem_ball (x := z) (by rw [mem_ball,dist_zero_right]; exact ht)
  exact ⟨hh.eq_of_nhds,by rw [hh.fderiv_eq]; simp,by linarith⟩

end Crossing.Contact
end
