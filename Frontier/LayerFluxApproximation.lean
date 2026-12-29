module

public import Frontier.LayerMollLimits
public import Frontier.LayerFluxPassage

@[expose] public section

/-! Construction of the smooth slope tests, using only the global value
and a.e. weighted directional budgets. No parametrization hypothesis. -/
open Set Filter Metric MeasureTheory LiMath.Analysis
open scoped Topology ContDiff NNReal ENNReal
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian Crossing.Alex
variable {n : ℕ} {q p x y z v e : Model.X n}
  {A C r : ℝ} {s k : Model.X n → ℝ} {L : ℝ≥0}


theorem exists_layer_flux_approx (hL : LipschitzWith L s) (hA : 0 ≤ A)
    (hs : ∀ q, |s q| ≤ A * reciprocalW q ^ 2)
    (hD : ∀ᵐ q ∂volume, ∀ v, |fderiv ℝ s q v| ≤ A*(reciprocalW q)^2*
        Real.sqrt (‖v‖^2 - inner ℝ (normal q) v ^2))
    (hC : 16*A ≤ C) : ∃ S, LayerFluxApprox s C S := by
  have hC' : 0 ≤ C := (mul_nonneg (by norm_num : (0:ℝ) ≤ 16) hA).trans hC
  rcases Nat.eq_zero_or_pos n with h | hn
  · subst n
    have hc : s = fun _ => s 0 := funext fun x => congrArg s (Subsingleton.elim x 0)
    refine ⟨fun _ => s, LayerFluxApprox.of_directional hC' ?_ ?_ ?_ ?_⟩
    · intro j
      rw [hc]
      exact contDiff_const
    · intro j z
      rw [← eq_sub_of_add_eq (reciprocalW_sq z)]
      exact (hs z).trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))
    · intro j z v
      rw [hc,fderiv_const_apply,zero_apply,abs_zero]
      positivity
    · exact Eventually.of_forall fun _ => ⟨tendsto_const_nhds,tendsto_const_nhds⟩
  let e : Model.X n := (EuclideanSpace.basisFun (Fin n) ℝ) ⟨0,hn⟩
  have he : ‖e‖ = 1 := (EuclideanSpace.basisFun (Fin n) ℝ).norm_eq_one _
  obtain ⟨k,hk,hks,hp,hm⟩ := exists_unit_kernel (volume : Measure (Model.X n))
  let t : ℕ → ℝ := fun j => 1 / ((j : ℝ) + 1)
  have hr (j : ℕ) : 0 < t j := by unfold t; positivity
  have hr' (j : ℕ) : t j ≤ 1 := by
    apply div_le_self zero_le_one
    simp
  have ht : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨fun j => layerMoll e k s (t j), LayerFluxApprox.mono
    (LayerFluxApprox.of_directional (by positivity) ?_ ?_ ?_ ?_) hC⟩
  · exact fun j => layerMoll_smooth he hL hk hks hp hm (hr j)
  · intro j z
    exact (layerMoll_value he hL hk.continuous hks hp hm (hr j) (hr' j) hA hs z).trans
      (mul_le_mul_of_nonneg_right (by linarith)
        (sub_nonneg.mpr (pow_le_one₀ (norm_nonneg _) (norm_normal_lt_one z).le)))
  · exact fun j => layerMoll_deriv he hL hk.continuous hks hp hm (hr j) (hr' j) hA hD
  · filter_upwards [(layerLift_lip he hL).ae_differentiableAt (μ := volume)] with z hz
    exact ⟨layerMoll_limit he hL hk hks hp hm hr ht z,
      layerMoll_limit_deriv he hL hk hks hp hm hr ht hz⟩

end Crossing.Contact
end
