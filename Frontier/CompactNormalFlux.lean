import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith

/-! One-dimensional normal flux of a compact cutoff over the negative
half-line. We truncate below both supports before applying finite FTC. -/

open Set Filter Metric MeasureTheory
open scoped Topology
noncomputable section
namespace Crossing.Contact

theorem compact_normal_integral {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ)
    (hc : HasCompactSupport ψ) :
    (∫ t in Iio (0:ℝ), deriv ψ t) = ψ 0 := by
  obtain ⟨b,hb⟩ := (hc.isCompact.union hc.deriv.isCompact).bddBelow
  let a := min b 0 - 1
  have ha : a ≤ 0 := by unfold a; linarith [min_le_right b (0:ℝ)]
  have hab : a < b := by unfold a; linarith [min_le_left b (0:ℝ)]
  have h0 : ψ a = 0 := by
    by_contra hn
    exact (not_le.mpr hab) (hb (Or.inl (subset_tsupport _ hn)))
  have hz : ∀ t ∈ Iic (0:ℝ) \ Ioc a 0, deriv ψ t = 0 := by
    intro t ht
    have hta : t ≤ a := le_of_not_gt (fun h => ht.2 ⟨h,ht.1⟩)
    by_contra hn
    exact (not_le.mpr (hta.trans_lt hab)) (hb (Or.inr (subset_tsupport _ hn)))
  rw [← integral_Iic_eq_integral_Iio,
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Iic
      (show Ioc a 0 ⊆ Iic 0 from fun _ ht => ht.2) hz,
    ← intervalIntegral.integral_of_le ha,intervalIntegral.integral_deriv_eq_sub
      (fun t _ => hψ.differentiable one_ne_zero t)
      ((hψ.continuous_deriv le_rfl).intervalIntegrable _ _), h0,sub_zero]

theorem scaled_normal_integral {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ)
    (hc : HasCompactSupport ψ) {r : ℝ} (hr : r ≠ 0) :
    (∫ t in Iio (0:ℝ), r⁻¹ * deriv ψ (r⁻¹ * t)) = ψ 0 := by
  let g := fun t : ℝ => ψ (r⁻¹ * t)
  have hg : ContDiff ℝ 1 g := hψ.comp (contDiff_const.mul contDiff_id)
  have hk : HasCompactSupport g := hc.comp_homeomorph
    (Homeomorph.mulLeft₀ r⁻¹ (inv_ne_zero hr))
  have hd : deriv g = fun t => r⁻¹ * deriv ψ (r⁻¹ * t) := by
    funext t
    have h := (hψ.differentiable one_ne_zero (r⁻¹ * t)).hasDerivAt.comp t
      (hasDerivAt_const_mul r⁻¹)
    exact h.deriv.trans (mul_comm _ _)
  rw [← hd,compact_normal_integral hg hk]
  simp [g]

end Crossing.Contact
end
