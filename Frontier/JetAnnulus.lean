import Frontier.JetError

/-! Two-sided comparison of directional mass with the infinitesimal trace. -/
open Set Filter Metric MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {U : Set (Model.X n)} {Y : Model.X n → Model.X n}
    {v w x : Model.X n} {A : Model.X n →L[ℝ] Model.X n}
    {μ : Measure (Model.X n)} {f : Model.X n → ℝ}

variable [IsLocallyFiniteMeasure μ]

theorem DirectionalMeasureOn.annulus (hm : DirectionalMeasureOn U Y v w μ)
    {t h B : ℝ} (ht : 0 < t) (hh : 0 < h) (hs : closedBall x (t+h) ⊆ U)
    (ha : 0 ≤ inner ℝ (A v) w)
    (hb : ∀ᵐ y ∂volume, y ∈ closedBall x (t+h) → ‖Y y - (Y x + A (y-x))‖ ≤ B) :
    let e := 2/h * ‖v‖ * (B * ‖w‖)
    μ.real (closedBall x t) ≤ volume.real (closedBall x (t+h)) * (inner ℝ (A v) w + e) ∧
    volume.real (closedBall x t) * inner ℝ (A v) w ≤ μ.real (closedBall x (t+h)) +
      volume.real (closedBall x (t+h)) * e := by
  obtain ⟨f,hf,hc,hf',h1,h0,hd⟩ := small_ball_mask x ht hh
  have hs' : tsupport f ⊆ closedBall x (t+h) :=
    closure_minimal (fun y hy => Classical.byContradiction fun hn => hy (h0 y hn)) isClosed_closedBall
  have hd' (y) : ‖fderiv ℝ f y‖ ≤ 2 / h := by
    apply (hd y).trans
    by_cases hy : y ∈ closedBall x (t+h) \ closedBall x t
    · exact le_of_eq (indicator_of_mem hy _)
    rw [indicator_of_notMem hy]
    positivity
  have hφ (ν : Measure (Model.X n)) [IsLocallyFiniteMeasure ν] :
      ν.real (closedBall x t) ≤ (∫ y, f y ∂ν) ∧
        (∫ y, f y ∂ν) ≤ ν.real (closedBall x (t+h)) := by
    have hi := hf.continuous.integrable_of_hasCompactSupport (μ := ν) hc
    have hj (r : ℝ) : Integrable ((closedBall x r).indicator (fun _ => (1:ℝ))) ν :=
      (integrable_indicator_iff measurableSet_closedBall).mpr
        (integrableOn_const measure_closedBall_lt_top.ne)
    have he (r : ℝ) :
        (∫ y, (closedBall x r).indicator (fun _ => (1:ℝ)) y ∂ν) = ν.real (closedBall x r) := by
      rw [integral_indicator measurableSet_closedBall]
      simp
    rw [← he t,← he (t+h)]
    constructor
    · apply integral_mono (hj _) hi
      intro y
      by_cases hy : y ∈ closedBall x t
      · rw [indicator_of_mem hy,h1 y hy]
      rw [indicator_of_notMem hy]
      exact (hf' y).1
    apply integral_mono hi (hj _)
    intro y
    by_cases hy : y ∈ closedBall x (t+h)
    · rw [indicator_of_mem hy]
      exact (hf' y).2
    rw [indicator_of_notMem hy,h0 y hy]
  have herr := abs_le.mp (hm.affine_error hf hc (hs'.trans hs) hs' (by positivity) hd' hb)
  dsimp only
  constructor
  · rw [mul_add]
    apply (hφ μ).1.trans
    linarith only [herr.2,mul_le_mul_of_nonneg_right (hφ volume).2 ha]
  apply (mul_le_mul_of_nonneg_right (hφ volume).1 ha).trans
  linarith only [herr.1,(hφ μ).2]

end Crossing.Contact
end
