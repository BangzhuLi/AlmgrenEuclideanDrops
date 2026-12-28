import Frontier.PerimeterMeasure

/-! The loss in a concentric two-scale inequality can be absorbed, with
a final coefficient independent of both the starting scale and the mass. -/
open Filter
open scoped Topology
namespace Crossing.Contact

theorem dyadic_power_growth {f : ℝ → ℝ} {d : ℕ} {A M R : ℝ}
    (ha : 0 ≤ A) (hm : 0 ≤ M) (hr : 0 < R) (hb : ∀ r > 0, f r ≤ M)
    (h : ∀ r, 0 < r → r < R → f r ≤ A * r ^ d + (2 * 2 ^ d : ℝ)⁻¹ * f (2 * r)) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), f r ≤ (2 * A + 1) * r ^ d := by
  let C := M / R ^ (d+1)
  have hC : 0 ≤ C := by unfold C; positivity
  have base (r : ℝ) (hR : R ≤ r) : f r ≤ 2 * A * r ^ d + C * r ^ (d+1) := by
    have hp := hr.trans_le hR
    calc
      _ ≤ M := hb r hp
      _ = C * R ^ (d+1) := (div_mul_cancel₀ M (by positivity : R ^ (d+1) ≠ 0)).symm
      _ ≤ C * r ^ (d+1) := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le hR _) hC
      _ ≤ _ := le_add_of_nonneg_left (by positivity)
  have aux (k : ℕ) (r : ℝ) (hp : 0 < r) (hk : R ≤ 2^k * r) :
      f r ≤ 2 * A * r ^ d + C * r ^ (d+1) := by
    induction k generalizing r with
    | zero => exact base r (by simpa using hk)
    | succ k ih =>
      rcases le_or_gt R r with hR|hR
      · exact base r hR
      have ht : R ≤ 2^k * (2*r) := by rwa [pow_succ,mul_assoc] at hk
      refine (h r hp hR).trans ?_
      refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (ih _ (by positivity) ht) (by positivity))).trans_eq ?_
      rw [mul_pow, mul_pow,pow_succ (2:ℝ)]
      field_simp
      ring
  have hc : Tendsto (fun r => C*r) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa only [mul_zero,id_eq] using (tendsto_const_nhds (x := C)).mul
      (tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0))
  filter_upwards [self_mem_nhdsWithin,hc.eventually (gt_mem_nhds zero_lt_one)] with r hr' ht
  have hp : 0 < r := hr'
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (R/r) (by norm_num : (1:ℝ) < 2)
  refine (aux k r hp ((div_lt_iff₀ hp).mp hk).le).trans ?_
  rw [pow_succ,add_mul,one_mul]
  nlinarith [mul_le_mul_of_nonneg_right (le_of_lt (show C*r < 1 from ht))
    (by positivity : 0 ≤ r ^ d)]

end Crossing.Contact
