import Frontier.PerimeterMeasure

/-! Iteration on nested radii. A deficit below scale d propagates down
shrinking shells around a fixed positive radius. -/
open Set Filter
open scoped Topology
namespace Crossing.Contact

theorem phase_iteration {m : ℝ → ℝ} {C R : ℝ} {d : ℕ}
    (hd : 1 ≤ d) (hR : 0 < R)
    (hm : ∀ r, 0 < r → r ≤ R → 0 < m r)
    (hmono : Monotone m)
    (hstep : ∀ s b, 0 < b → 2*b ≤ s → s ≤ R → m s ≤ C * b ^ d →
        m (s-b) ≤ (1/2:ℝ) ^ d * m s) :
    C * (R/4) ^ d < m R := by
  by_contra! h
  let b (i : ℕ) := (1/2:ℝ)^i * (R/4)
  let s (i : ℕ) := R/2 + 2 * b i
  have hb (i : ℕ) : 0 < b i := by unfold b; positivity
  have hs (i) : s i ≤ R := by
    have ha : b i ≤ R/4 := mul_le_of_le_one_left (by positivity)
      (pow_le_one₀ (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num))
    unfold s
    linarith
  have ht (i) : 2*b i ≤ s i := le_add_of_nonneg_left (half_pos hR).le
  have hi (i : ℕ) : m (s i) ≤ C * b i ^ d := by
    induction i with
    | zero =>
      simpa only [s,b,pow_zero,one_mul,show R/2+2*(R/4)=R by ring] using h
    | succ i ih =>
      have h₁ : b (i+1) = 1/2*b i := by unfold b; rw [pow_succ]; ring
      have h₂ : s (i+1) = s i-b i := by unfold s; rw [h₁]; ring
      rw [h₂,h₁,mul_pow]
      exact (hstep _ _ (hb i) (ht i) (hs i) ih).trans
        ((mul_le_mul_of_nonneg_left ih (by positivity : 0 ≤ (1/2:ℝ)^d)).trans_eq (by ring))
  have htend : Tendsto b atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
        (by norm_num)).mul_const (R/4)
  have htend' : Tendsto (fun i => C * b i ^ d) atTop (𝓝 0) := by
    simpa only [zero_pow (by omega : d ≠ 0),mul_zero] using (htend.pow d).const_mul C
  exact (hm _ (half_pos hR) (half_le_self hR.le)).not_ge
    (ge_of_tendsto htend' (Eventually.of_forall fun i =>
      (hmono (show R/2 ≤ s i from le_add_of_nonneg_right (by unfold b; positivity))).trans (hi i)))

end Crossing.Contact
