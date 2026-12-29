module

public import Frontier.SmoothOuter
public import Frontier.DirectionalLimit

@[expose] public section

/-! Convergence of scalar pairings for the outer limit. -/
open Set Filter MeasureTheory MeasureTheory.Measure Metric
open scoped Topology NNReal ENNReal
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian Crossing.Alex

variable {n : ℕ} {K E : Set (Model.X n)} {p T : Model.X n → Model.X n}
    {φ Φ ψ β J f : Model.X n → ℝ} {H U : Model.X n → Model.X n →L[ℝ] Model.X n}
    {B C R : ℝ≥0} {Y : ℕ → Model.X n → Model.X n} {v w : Model.X n} {M L : ℝ}

private theorem scalar_pairing {μ : Measure (Model.X n)}
    {Z : Model.X n → Model.X n} (w : Model.X n)
    (hi : Integrable (fun y => f y • Z y) μ) :
    Integrable (fun y => f y * inner ℝ (Z y) w) μ ∧
    (∫ y, f y * inner ℝ (Z y) w ∂μ) = inner ℝ (∫ y, f y • Z y ∂μ) w := by
  have he (y) : innerSL ℝ w (f y • Z y) = f y * inner ℝ (Z y) w := by
    change inner ℝ w (f y • Z y) = _
    rw [real_inner_smul_right, real_inner_comm]
  constructor
  · simp only [← he]
    exact (innerSL ℝ w).integrable_comp hi
  · rw [← real_inner_comm (∫ y, f y • Z y ∂μ) w]
    simp only [← he]
    exact (innerSL ℝ w).integral_comp_comm hi

private theorem smooth_self (hT : ContDiff ℝ 2 T)
    (ht : LipschitzWith B T) : LipSmoothing T B (fun _ => T) := by
  refine ⟨fun _ => hT,fun _ => ht, fun _ _ => norm_fderiv_le_of_lipschitz ℝ ht,
    fun j y => ?_, ?_, fun _ _ => tendsto_const_nhds⟩
  · rw [dist_self]; positivity
  · rw [Metric.tendstoUniformly_iff]
    exact fun ε hε => Eventually.of_forall fun j y => by simpa using hε

theorem LipSmoothing.outer_pairings (hY : LipSmoothing T B Y)
    (hT : LipschitzWith B T) (hd : TransportDefect K E p Φ ψ H U β J)
    (ht : TransportConclusion volume K E p φ Φ ψ H U C R) (hv : ‖v‖ ≤ 1)
    (w : Model.X n) (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f)
    (hM : 0 ≤ M) (hm : ∀ y, |f y| ≤ M) :
    IntegrableOn (fun y => fderiv ℝ f y v * inner ℝ (T (gradient ψ y)) w) E ∧
    Tendsto (fun j => ∫ y in E, fderiv ℝ f y v * inner ℝ (Y j (gradient ψ y)) w)
      atTop (𝓝 (∫ y in E, fderiv ℝ f y v * inner ℝ (T (gradient ψ y)) w)) ∧
    IntegrableOn (fun y => f y * inner ℝ (fderiv ℝ T (gradient ψ y) (U y v)) w) E ∧
    Tendsto (fun j => ∫ y in E, f y * inner ℝ (fderiv ℝ (Y j) (gradient ψ y) (U y v)) w)
      atTop (𝓝 (∫ y in E, f y * inner ℝ (fderiv ℝ T (gradient ψ y) (U y v)) w)) := by
  have hb j y : ‖Y j (gradient ψ y)‖ ≤ ((B : ℝ) * (C : ℝ) + ‖T 0‖) + (B : ℝ) := by
    refine (norm_le_insert' _ (T (gradient ψ y))).trans (add_le_add
      (lip_bound_at_zero hT (gradient_norm_le_lip ht.backward.2 _)) ?_)
    rw [← dist_eq_norm]
    exact (hY.error _ _).trans (div_le_self B.2 (by simp))
  obtain ⟨ha,ha'⟩ := directional_test_limit (E := E) (Y := fun j y => Y j (gradient ψ y))
    (T := fun y => T (gradient ψ y)) hf hc v w
    (fun j => (hY.lip j).continuous.measurable.comp (gradient_measurable _))
    hb (Eventually.of_forall fun y => hY.pointwise _)
  have hl {T' : Model.X n → Model.X n} {Y' : ℕ → Model.X n → Model.X n}
      (h : LipSmoothing T' B Y') (h' : LipschitzWith B T') :=
    h.outer_integral_limit (a := fun _ => f) (b := f) h' hd ht hv hM
      (fun _ => hf.continuous.measurable.aestronglyMeasurable)
      (fun _ => Eventually.of_forall hm) (Eventually.of_forall fun _ => tendsto_const_nhds)
  obtain ⟨hi,hlim⟩ := hl hY hT
  have hs := scalar_pairing w hi
  refine ⟨ha,ha',hs.1,?_⟩
  rw [hs.2]
  refine (hlim.inner (tendsto_const_nhds (x := w))).congr' (Eventually.of_forall fun j => ?_)
  exact (scalar_pairing w (hl (smooth_self (hY.smooth j) (hY.lip j)) (hY.lip j)).1).2.symm

end Crossing.Contact
end
