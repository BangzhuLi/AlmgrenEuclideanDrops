module

public import Frontier.FrozenTaylor

@[expose] public section

/-! A linear residual in the frozen equation yields an affine
approximation with error O(t⁴) on every ball of radius t³, by
averaging at the intermediate radius t². -/
open Set Filter MeasureTheory Metric LiMath.Analysis
open scoped Topology NNReal ContDiff
noncomputable section
namespace Crossing.Contact

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
  {μ : Measure X} [μ.IsAddHaarMeasure]
  {V : X → X} {L : ℝ≥0} {b : X → ℝ} {t : ℝ}


variable {R : X →L[ℝ] X} {D : Set X} {B r s : ℝ} {x : X}

/-- One approximation at an arbitrary center and admissible scale. -/
theorem frozen_affine_bound (hV : LipschitzOnWith L V D) (hb : RadialUnit μ b)
    (hD : R.det ≠ 0) (hR : ‖R‖ ≤ 1) (hc : ∀ a, ‖a‖ ≤ 2 * ‖R a‖)
    (hB : 0 ≤ B)
    (hmean : ∀ y t, 0 < t → closedBall y t ⊆ D →
      ‖frozenMean μ b R V t y - V y‖ ≤ B * (‖y-x‖ + t) * t)
    (ht : 0 < t) (ht' : t ≤ 1) (hi : closedBall x (2*t^2) ⊆ D) :
    ∃ P : X →L[ℝ] X, ∀ w, ‖w‖ ≤ t^3 →
      ‖V (x+w) - V x - P w‖ ≤
        (3*B + 4 * radialKernelCost μ b * ((lipschitzExtensionConstant X * L : ℝ≥0) : ℝ))*t^4 := by
  obtain ⟨U,hU,he⟩ := hV.extend_finite_dimension
  have ht₂ : 0 < t^2 := sq_pos_of_pos ht
  obtain ⟨P,hP⟩ := frozen_taylor hU hb hD hR hc x ht₂
  let F := frozenMean μ b R U (t^2)
  have hf (y : X) (hy : ‖y-x‖ ≤ t^2) : ‖F y - V y‖ ≤ B * (‖y-x‖ + t^2) * t^2 := by
    have hy' : closedBall y (t^2) ⊆ D := by
      refine Subset.trans ?_ hi
      intro z hz
      rw [mem_closedBall]
      rw [← dist_eq_norm] at hy
      rw [mem_closedBall] at hz
      exact (dist_triangle z y x).trans (by linarith only [hy,hz])
    have hs := (closedBall_subset_closedBall
      (mul_le_of_le_one_left ht₂.le hR)).trans hy'
    unfold F
    rw [← frozen_mean_congr hb ht₂ hs he]
    exact hmean _ _ ht₂ hy'
  have h₀ : ‖F x - V x‖ ≤ B * t^4 := by
    refine (hf x (by simpa using ht₂.le)).trans ?_
    rw [sub_self,norm_zero]
    exact le_of_eq (by ring)
  refine ⟨P,fun w hw => ?_⟩
  have hw' : ‖x+w-x‖ ≤ t^2 := by
    rw [add_sub_cancel_left]
    exact hw.trans (pow_le_pow_of_le_one ht.le ht' (by decide))
  have h₁ : ‖V (x+w) - F (x+w)‖ ≤ 2 * B * t^4 := by
    rw [norm_sub_rev]
    refine (hf _ hw').trans ?_
    calc
      _ ≤ B * (t^2 + t^2) * t^2 := by gcongr
      _ = _ := by ring
  let L' : ℝ := ((lipschitzExtensionConstant X * L : ℝ≥0) : ℝ)
  have h₂ : ‖F (x+w) - F x - P w‖ ≤ 4 * radialKernelCost μ b * L' * t^4 := by
    have hdiv : 2 * ‖w‖ / t^2 ≤ 2*t := by
      rw [div_le_iff₀ ht₂]
      linarith only [hw]
    have hcost := radialKernelCost_nonneg μ b
    refine (hP w).trans ?_
    calc
      _ ≤ radialKernelCost μ b * (L' * t^2) * (2*t)^2 := by
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hdiv 2)
          (mul_nonneg hcost (by positivity))
      _ = _ := by ring
  rw [show V (x+w) - V x - P w =
    (V (x+w) - F (x+w)) + (F x - V x) + (F (x+w) - F x - P w) by abel]
  refine (norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add h₁ h₀)) h₂ |>.trans ?_)
  unfold L'
  exact le_of_eq (by ring)

/-- The approximation scale and constant can be chosen uniformly
on any smaller ball. The matrix may vary from center to center. -/
theorem frozen_affine_uniform (hs : s < r/4)
    (hV : LipschitzOnWith L V (ball 0 (r/4))) (hb : RadialUnit μ b) (hB : 0 ≤ B)
    (hf : ∀ x ∈ ball (0:X) (r/4), ∃ R : X →L[ℝ] X, R.det ≠ 0 ∧ ‖R‖ ≤ 1 ∧
      (∀ a, ‖a‖ ≤ 2 * ‖R a‖) ∧ ∀ y t, 0 < t → closedBall y t ⊆ ball (0:X) (r/4) →
        ‖frozenMean μ b R V t y - V y‖ ≤ B * (‖y-x‖ + t) * t) :
    ∃ ρ C : ℝ, 0 < ρ ∧ 0 ≤ C ∧ ∀ x ∈ ball (0:X) s, ∀ t : ℝ, 0 < t → t ≤ ρ →
      ∃ P : X →L[ℝ] X, ∀ w, ‖w‖ ≤ t^3 → ‖V (x+w) - V x - P w‖ ≤ C*t^4 := by
  have hcost := radialKernelCost_nonneg μ b
  refine ⟨min 1 ((r/4 - s)/2),
    3*B + 4 * radialKernelCost μ b * ((lipschitzExtensionConstant X * L : ℝ≥0) : ℝ),
    lt_min one_pos (by linarith only [hs]),by positivity,?_⟩
  intro x hx t ht ht'
  obtain ⟨R,hD,hR,hc,hmean⟩ := hf x (ball_subset_ball hs.le hx)
  obtain ⟨hu,hu'⟩ := le_min_iff.mp ht'
  refine frozen_affine_bound hV hb hD hR hc hB hmean ht hu ?_
  intro y hy
  rw [mem_ball] at hx ⊢
  rw [mem_closedBall] at hy
  apply lt_of_le_of_lt (dist_triangle y x 0)
  have hsq := mul_le_of_le_one_right ht.le hu
  linarith only [hx,hy,hsq,hu']

end Crossing.Contact
end
