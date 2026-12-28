import Frontier.HalfTest

/-! Control of rescaled test kernels away from a fixed thin normal strip.
The mass scale r^{-n} follows from the same L39 test with factor r^{n-1}. -/
open Set Filter Metric MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {E : Set (Model.X n)} {x : Model.X n} {ε δ L : ℝ}

theorem reduced_scaled_test (hn : 1 ≤ n) (he : Model.finitePerimeter E)
    (hv : volume E ≠ ⊤) (hx : x ∈ reducedBoundary E)
    (hd : 0 < δ) (hd' : δ ≤ 1) (hL : 0 < L) (hε : 0 < ε) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ D : Model.X n → ℝ, Measurable D → Integrable D volume →
      Function.support D ⊆ ball x (6*r) →
      (∀ y, |inner ℝ (outerNormal E x) (y-x)| < δ*r → D y = 0) →
      (∀ y, ‖D y‖ ≤ L/r^n) →
      |(∫ y in E, D y) - (∫ y in {y | inner ℝ (outerNormal E x) (y-x) < 0}, D y)| ≤
        ε := by
  filter_upwards [self_mem_nhdsWithin,reduced_plateau_test hn he hv hx hd hd' hL hε]
    with r hr h
  change 0 < r at hr
  intro D hD hi hs hz hu
  have hb (y : Model.X n) : ‖r^(n-1) * D y‖ ≤ L/r := by
    rw [norm_mul,Real.norm_of_nonneg (by positivity : 0 ≤ r^(n-1))]
    refine (mul_le_mul_of_nonneg_left (hu y) (by positivity : 0 ≤ r^(n-1))).trans_eq ?_
    have hp : r * r^(n-1) = r^n := by rw [← pow_succ',Nat.sub_add_cancel hn]
    rw [← hp]
    field_simp
  have ht := h (fun y => r^(n-1) * D y) (measurable_const.mul hD)
    (hi.const_mul _) (fun y hy => hs <| by
      intro hy'
      exact hy <| by simp [show D y = 0 from hy']) (fun y hy => by rw [hz y hy,mul_zero]) hb
  rw [integral_const_mul,integral_const_mul,← mul_sub,abs_mul,
      abs_of_pos (by positivity : 0 < r^(n-1)),mul_comm ε] at ht
  exact le_of_mul_le_mul_left ht (by positivity)

end Crossing.Contact
end
