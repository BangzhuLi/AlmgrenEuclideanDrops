module

public import Frontier.ZeroBallBump
public import Mathlib.MeasureTheory.Covering.Differentiation
public import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace

@[expose] public section

/-! A zero local variational perimeter forces the characteristic function
to be almost everywhere constant on the entire open ball. -/
open Set Filter Metric MeasureTheory MeasureTheory.Measure LiMath.Analysis
open scoped Topology ENNReal
noncomputable section
namespace Crossing.Contact

variable {n : ℕ} {E : Set (Model.X n)} {y : Model.X n} {r : ℝ}

private theorem ball_density_ae (hE : MeasurableSet E) :
    ∀ᵐ x ∂volume, Tendsto (fun s : ℝ =>
      volume.real (E ∩ closedBall x s) / volume.real (closedBall x s))
      (𝓝[>] 0) (𝓝 (E.indicator (fun _ => (1:ℝ)) x)) := by
  filter_upwards [Besicovitch.ae_tendsto_measure_inter_div_of_measurableSet volume hE] with x hx
  have hfin : E.indicator (1 : Model.X n → ℝ≥0∞) x ≠ ⊤ := by
    by_cases hz : x ∈ E <;> simp [hz]
  have h := (ENNReal.tendsto_toReal hfin).comp hx
  by_cases hz : x ∈ E <;>
    simpa [Function.comp_def, Measure.real, ENNReal.toReal_div, hz] using h

private theorem double_ball_volume (x w : Model.X n) {s : ℝ} (hs : 0 < s) :
    volume.real (closedBall w (2*s)) = (2:ℝ)^n * volume.real (closedBall x s) := by
  rw [addHaar_real_closedBall' volume w (by positivity), addHaar_real_closedBall' volume x hs.le,
    show Module.finrank ℝ (Model.X n) = n from finrank_euclideanSpace_fin, mul_pow, mul_assoc]

/-- Positive measure on both sides would give two density points.
The smooth test bound compares the density at radius s around one
with the density at radius 2s around the other, which is impossible. -/
theorem zero_test_ball_dichotomy (hE : MeasurableSet E) (_hr : 0 < r)
    (hZ : ∀ Z, Model.test Z (ball y r) → (∫ z in E, traceDiv Z z) ≤ 0) :
    volume (E ∩ ball y r) = 0 ∨ volume (Eᶜ ∩ ball y r) = 0 := by
  by_contra! h
  obtain ⟨x,hx,hx'⟩ := exists_mem_of_measure_ne_zero_of_ae h.1
    (ae_restrict_of_ae (ball_density_ae hE))
  obtain ⟨w,hw,hw'⟩ := exists_mem_of_measure_ne_zero_of_ae h.2
    (ae_restrict_of_ae (ball_density_ae hE))
  rw [indicator_of_mem hx.1] at hx'
  rw [indicator_of_notMem (show w ∉ E from hw.1)] at hw'
  have hs : ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < s := self_mem_nhdsWithin
  have ht : Tendsto (fun s : ℝ => 2*s) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((tendsto_id.mono_left nhdsWithin_le_nhds :
      Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0)).const_mul 2)
  have ht' : Tendsto (fun s : ℝ => 2*s) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨ht,hs.mono fun _ h' => mul_pos two_pos h'⟩
  have hx0 : ∀ᶠ s in 𝓝[>] (0:ℝ), dist x y + 2*s < r :=
    (ht.const_add _).eventually (gt_mem_nhds (by simpa using mem_ball.mp hx.2))
  have hw0 : ∀ᶠ s in 𝓝[>] (0:ℝ), dist w y + 2*s < r :=
    (ht.const_add _).eventually (gt_mem_nhds (by simpa using mem_ball.mp hw.2))
  have hle : (1:ℝ) ≤ (2:ℝ)^n * 0 := by
    refine le_of_tendsto_of_tendsto hx' ((hw'.comp ht').const_mul ((2:ℝ)^n)) ?_
    filter_upwards [hs,hx0,hw0] with s hs' hxw hww
    have hm := zero_test_ball_mass_le hE hZ hs' (by linarith : s < 2*s) hxw hww
    simp only [Function.comp_apply]
    rw [double_ball_volume x w hs', ← mul_div_assoc, mul_div_mul_left _ _ (by positivity)]
    exact div_le_div_of_nonneg_right hm measureReal_nonneg
  rw [mul_zero] at hle
  exact one_pos.not_ge hle

end Crossing.Contact
end
