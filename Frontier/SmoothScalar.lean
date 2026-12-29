module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

@[expose] public section

open ContinuousLinearMap Metric MeasureTheory Function
open scoped Convolution NNReal ContDiff
namespace Crossing.Contact

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

/-- Mollify on the whole space. Positivity and unit mass preserve both the
    Lipschitz constant and the closed interval centered at one. -/
theorem smooth_scalar {β : X → ℝ} {L : ℝ≥0} {E ε : ℝ}
    (hβ : LipschitzWith L β) (hb : ∀ x, |1 - β x| ≤ E) (hε : 0 < ε) :
    ∃ γ : X → ℝ, ContDiff ℝ 2 γ ∧ LipschitzWith L γ ∧
      (∀ x, |1 - γ x| ≤ E) ∧ (∀ x, |γ x - β x| ≤ ε) := by
  borelize X
  let μ : Measure X := Measure.addHaar
  obtain ⟨r, hr, hLr⟩ := exists_pos_mul_lt hε (L : ℝ)
  let φ : ContDiffBump (0 : X) := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  have hi : Integrable φ μ := φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport
  have hp : 0 < ∫ z, φ z ∂μ := by
    rw [integral_pos_iff_support_of_nonneg φ.nonneg' hi, φ.support_eq]
    exact measure_ball_pos μ 0 hr
  let p : X → ℝ := fun t => φ t / ∫ z, φ z ∂μ
  have hn : ∀ t, 0 ≤ p t := fun t => div_nonneg φ.nonneg hp.le
  have hmass : ∫ t, p t ∂μ = 1 := by
    unfold p
    rw [integral_div, div_self hp.ne']
  have hs : support p ⊆ support φ := by
    unfold p
    rw [support_div]
    exact Set.inter_subset_left
  have hrp : support p ⊆ ball 0 r := hs.trans φ.support_eq.subset
  have hc : HasCompactSupport p := φ.hasCompactSupport.mono hs
  have hd : ContDiff ℝ ((2 : ℕ∞) : ℕ∞ω) p := φ.contDiff.div_const _
  have hpi : Integrable p μ := hd.continuous.integrable_of_hasCompactSupport hc
  refine ⟨p ⋆[lsmul ℝ ℝ, μ] β, ?_, ?_, ?_, ?_⟩
  · exact hc.contDiff_convolution_left _ hd hβ.continuous.locallyIntegrable
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    have hint (x : X) : Integrable (fun t => p t * β (x - t)) μ :=
      hc.convolutionExists_left_of_continuous_right (lsmul ℝ ℝ)
        hpi.locallyIntegrable hβ.continuous x
    change dist (∫ t, p t * β (x - t) ∂μ) (∫ t, p t * β (y - t) ∂μ) ≤ _
    rw [dist_eq_norm, ← integral_sub (hint x) (hint y)]
    calc
      _ ≤ ∫ t, p t * ((L : ℝ) * dist x y) ∂μ := by
        apply norm_integral_le_of_norm_le (hpi.mul_const _)
        apply Filter.Eventually.of_forall
        intro t
        rw [← mul_sub, norm_mul, Real.norm_of_nonneg (hn t), ← dist_eq_norm]
        apply mul_le_mul_of_nonneg_left _ (hn t)
        simpa only [dist_sub_right] using hβ.dist_le_mul (x - t) (y - t)
      _ = _ := by rw [integral_mul_const, hmass, one_mul]
  · intro x
    rw [← Real.dist_eq, dist_comm]
    apply dist_convolution_le ((abs_nonneg _).trans (hb x)) hrp hn hmass
      hβ.continuous.aestronglyMeasurable
    intro y _
    rw [dist_comm, Real.dist_eq]
    exact hb y
  · intro x
    rw [← Real.dist_eq]
    apply dist_convolution_le hε.le hrp hn hmass hβ.continuous.aestronglyMeasurable
    intro y hy
    exact (hβ.dist_le_mul y x).trans
      ((mul_le_mul_of_nonneg_left (Metric.mem_ball.mp hy).le L.coe_nonneg).trans hLr.le)

end Crossing.Contact
