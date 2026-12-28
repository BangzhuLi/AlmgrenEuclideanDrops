import Frontier.TraceMollLocal
import Frontier.PotentialMoll
import Frontier.SmoothGradient

/-! A trace test with the exact volume kernel from potentialMoll.
Only local agreement is needed. -/
open Set MeasureTheory Filter Metric
open scoped NNReal ENNReal Topology
noncomputable section
namespace Crossing.Contact
open Crossing.Alex
variable {n : ℕ} {k ψ φ : Model.X n → ℝ} {r : ℝ} {L : ℝ≥0}
    {V U : Set (Model.X n)} {m : Measure (Model.X n)} {y : Model.X n}

theorem TraceMeasureOn.moll_trace (h : TraceMeasureOn V ψ m)
    (hi : LocallyIntegrable (gradient ψ) volume)
    (hk : ContDiff ℝ 1 k) (hs : Function.support k ⊆ ball 0 1)
    (hr : 0 < r) (hy : closedBall y r ⊆ V) :
    (∫ x, k (r⁻¹ • (y-x)) / r^n ∂m) = LinearMap.trace ℝ (Model.X n)
      (fderiv ℝ (moll volume k (gradient ψ) r) y).toLinearMap := by
  let p := fun z => k (r⁻¹ • z) / r^n
  have hp : ContDiff ℝ 1 p := (hk.comp (contDiff_id.const_smul r⁻¹)).div_const _
  have hsp : Function.support p ⊆ ball 0 r := by
    intro z hz
    have h₀ : k (r⁻¹ • z) ≠ 0 := fun e => hz (by simp [p,e])
    have h₁ := mem_ball_zero_iff.mp (hs h₀)
    rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hr,
      inv_mul_lt_iff₀ hr,mul_one] at h₁
    exact mem_ball_zero_iff.mpr h₁
  have hcp : HasCompactSupport p := HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall 0 r) (hsp.trans ball_subset_closedBall)
  have hu : tsupport (fun x => p (y-x)) ⊆ V := by
    refine Subset.trans (closure_minimal ?_ isClosed_closedBall) hy
    intro x hx
    have hh := mem_ball_zero_iff.mp (hsp (show p (y-x) ≠ 0 from hx))
    rw [mem_closedBall,dist_comm,dist_eq_norm]
    exact hh.le
  have he : moll volume k (gradient ψ) r = fun z => ∫ x, p (z-x) • gradient ψ x :=
    funext fun z => moll_volume_rescaled k (gradient ψ) hr z
  rw [he]
  exact h.convolution hi hp hcp hu

theorem TraceMeasureOn.potentialMoll_trace (h : TraceMeasureOn V ψ m)
    (ho : IsOpen V) (he : EqOn ψ φ V)
    (hl : LipschitzWith L φ) (hc : ConvexOn ℝ univ φ)
    (hk : ContDiff ℝ 2 k) (hs : Function.support k ⊆ ball 0 1)
    (hp : ∀ z, 0 ≤ k z) (hm : ∫ z, k z = 1)
    (hr : 0 < r) (hy : closedBall y r ⊆ V) :
    (∫ x, k (r⁻¹ • (y-x)) / r^n ∂m) = LinearMap.trace ℝ (Model.X n)
      (fderiv ℝ (gradient (potentialMoll volume k φ r)) y).toLinearMap := by
  have hi : LocallyIntegrable (gradient φ) volume := by
    refine locallyIntegrable_iff.mpr fun K hK => ?_
    have hI : IntegrableOn (fun _ => (L : ℝ)) K volume :=
      integrableOn_const hK.measure_lt_top.ne
    exact hI.mono' (gradient_measurable φ).aestronglyMeasurable
      (Eventually.of_forall (gradient_norm_le_lip hl))
  rw [(smooth_potential_moll hl hc hk hs hp hm hr).2.2.2]
  exact (h.replace ho he).moll_trace hi (hk.of_le (by norm_num)) hs hr hy

end Crossing.Contact
end
