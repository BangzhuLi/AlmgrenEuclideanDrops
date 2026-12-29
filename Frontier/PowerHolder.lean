module

public import Frontier.PowerScales

@[expose] public section

/-! Convert integer-scale moduli into a genuine Hölder inequality on
the entire domain, using a uniform bound for large increments. -/
open Set Filter Metric
open scoped Topology ContDiff
noncomputable section
namespace Crossing.Contact

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : E → F} {D : Set E} {L β : ℝ}

theorem holder_of_power_oscillations
    (hd : ∀ x ∈ D, ‖fderiv ℝ V x‖ ≤ L)
    (h : ∀ k, PowerOscillation V D k) (hβ : 0 < β) (hβ' : β < 1) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ D, ∀ y ∈ D,
      ‖fderiv ℝ V x - fderiv ℝ V y‖ ≤ M * ‖x-y‖ ^ β := by
  obtain ⟨k,hk⟩ := exists_nat_gt (2*β/(1-β))
  have he : ((k+2 : ℕ):ℝ)*β ≤ k := by
    push_cast
    linarith only [(div_lt_iff₀ (sub_pos.mpr hβ')).mp hk]
  obtain ⟨ρ,C,hρ,hC,hm⟩ := h k
  let δ := min ρ 1
  have hδ : 0 < δ := by unfold δ; positivity
  let a := δ^(k+2)
  have ha : 0 < a := by unfold a; positivity
  let M := max C (2*L / a^β)
  have hM : 0 ≤ M := hC.trans (le_max_left _ _)
  refine ⟨M,hM,?_⟩
  intro x hx y hy
  by_cases heq : x = y
  · rw [heq,sub_self,norm_zero]
    exact mul_nonneg hM (Real.rpow_nonneg (norm_nonneg _) _)
  have hp : 0 < ‖x-y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr heq)
  by_cases hsmall : ‖x-y‖ ≤ a
  · let t := ‖x-y‖ ^ (((k+2:ℕ):ℝ)⁻¹)
    have ht : 0 < t := Real.rpow_pos_of_pos hp _
    have ht' : t^(k+2) = ‖x-y‖ :=
      Real.rpow_inv_natCast_pow hp.le (by omega : k+2 ≠ 0)
    have htd : t ≤ δ := by
      by_contra! hlt
      have hh := pow_lt_pow_left₀ hlt hδ.le (by omega : k+2 ≠ 0)
      exact (not_lt.mpr hsmall) (hh.trans_eq ht')
    have he' : t^k ≤ ‖x-y‖^β := by
      rw [← ht',← Real.rpow_natCast,← Real.rpow_natCast,← Real.rpow_mul ht.le]
      exact Real.rpow_le_rpow_of_exponent_ge ht (htd.trans (min_le_right _ _)) he
    exact (hm x hx y hy _ ht (htd.trans (min_le_left _ _))
      ((norm_sub_rev _ _).trans_le ht'.symm.le)).trans
      (mul_le_mul (le_max_left _ _) he' (by positivity) hM)
  · have hh : 2*L ≤ M*a^β := (div_le_iff₀ (by positivity : 0 < a^β)).mp
      (le_max_right _ _)
    refine (norm_sub_le _ _).trans ((add_le_add (hd _ hx) (hd _ hy)).trans ?_)
    rw [← two_mul]
    exact hh.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow ha.le (not_le.mp hsmall).le hβ.le) hM)

end Crossing.Contact
end
