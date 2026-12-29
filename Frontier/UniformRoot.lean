module

public import Frontier.SqrtError

@[expose] public section

/-! A common L¹ majorant, independent of the test and both directions. -/
open Set Filter MeasureTheory
open scoped Topology
noncomputable section
namespace Crossing.Contact

def rootControl (L j h : ℝ) : ℝ := 4 * Real.sqrt (L * j * h) + 2 * Real.sqrt j

theorem rootControl_nonneg (L j h : ℝ) : 0 ≤ rootControl L j h := by
  unfold rootControl
  positivity

theorem rootControl_mono {L a b c d : ℝ} (hL : 0 ≤ L) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : a ≤ b) (h' : c ≤ d) :
    rootControl L a c ≤ rootControl L b d := by
  apply add_le_add
  · exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
      (mul_le_mul (mul_le_mul_of_nonneg_left h hL) h' hc (mul_nonneg hL hb))) (by norm_num)
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h) (by norm_num)

theorem uniform_root_control {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {L B : ℝ} {j h : ℕ → Ω → ℝ} (hL : 0 ≤ L)
    (hj : ∀ i, Integrable (j i) μ) (hh : ∀ i, Integrable (h i) μ)
    (hj0 : ∀ i, ∀ᵐ x ∂μ, 0 ≤ j i x) (hh0 : ∀ i, ∀ᵐ x ∂μ, 0 ≤ h i x)
    (hb : ∀ i, (∫ x, h i x ∂μ) ≤ B)
    (h0 : Tendsto (fun i => ∫ x, j i x ∂μ) atTop (𝓝 0)) :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      ∀ i (f : Ω → ℝ) (M : ℝ),
        (∀ᵐ x ∂μ, |f x| ≤ M * rootControl L (j i x) (h i x)) →
        |∫ x, f x ∂μ| ≤ M * ε i := by
  let F := fun i x => rootControl L (j i x) (h i x)
  have hm i : AEStronglyMeasurable (F i) μ := by
    have hc : Continuous (fun t : ℝ × ℝ => rootControl L t.1 t.2) := by
      unfold rootControl
      fun_prop
    exact hc.comp_aestronglyMeasurable ((hj i).1.prodMk (hh i).1)
  have he i : ∀ᵐ x ∂μ, ‖F i x‖ ≤ 4 * Real.sqrt (L * j i x * h i x) + 2 * Real.sqrt (j i x) := by
    refine Eventually.of_forall fun x => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (rootControl_nonneg _ _ _)]
    exact le_rfl
  have hi i := (integral_sqrt_error_le hL (hj i) (hh i) (hj0 i) (hh0 i) (hm i) (he i)
    zero_lt_one).1
  have ht := (tendsto_integral_sqrt_error (ν := fun _ : ℕ => μ) (B := B + μ.real univ)
    (J := j) (H := h) (F := F) hL (Eventually.of_forall hj) (Eventually.of_forall hh)
    (Eventually.of_forall hj0) (Eventually.of_forall hh0) (Eventually.of_forall hm)
    (Eventually.of_forall he) (Eventually.of_forall fun i => add_le_add (hb i) le_rfl) h0).2
  refine ⟨_,ht, fun i f M h => ?_⟩
  rw [← integral_const_mul, ← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le ((hi i).const_mul M)
    (h.mono fun x hx => by simpa only [Real.norm_eq_abs] using hx)

end Crossing.Contact
end
