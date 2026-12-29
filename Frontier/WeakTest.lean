module

public import Frontier.InnerTest
public import Frontier.OuterTest

@[expose] public section

/-! Distributional derivative of the displacement at one transport scale. -/
open Set Filter MeasureTheory MeasureTheory.Measure Metric
open scoped Topology NNReal ENNReal
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian Crossing.Alex

variable {n : ℕ} {K E : Set (Model.X n)} {p T : Model.X n → Model.X n}
    {φ Φ ψ β J f : Model.X n → ℝ} {H U : Model.X n → Model.X n →L[ℝ] Model.X n}
    {B C R : ℝ≥0} {Y : ℕ → Model.X n → Model.X n} {v w : Model.X n} {M L : ℝ}

/-- No hypothesis excluding singular second derivatives. -/
theorem displacement_test_defect (he : Bornology.IsBounded E) (hp : Model.finitePerimeter E)
    (hd : TransportDefect K E p Φ ψ H U β J)
    (ht : TransportConclusion volume K E p φ Φ ψ H U C R)
    (hT : LipschitzWith B T)
    {u : ℕ → Model.X n → ℝ} (hs : GradientSequence ψ C u)
    (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) (ha : tsupport f ⊆ interior E)
    (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1)
    (hM : 0 ≤ M) (hm : ∀ y, |f y| ≤ M)
    (hb : ∀ i y, f y ≠ 0 → ‖gradient (u i) y‖ ≤ L) :
    IntegrableOn (fun y => f y * inner ℝ (fderiv ℝ T (gradient ψ y) (U y v) - v) w) E ∧
    |(∫ y in E, fderiv ℝ f y v * inner ℝ (T (gradient ψ y) - y) w) +
      (∫ y in E, f y * inner ℝ (fderiv ℝ T (gradient ψ y) (U y v) - v) w)| ≤
      M * (B : ℝ) * W L ^ 3 * inverseLoss E ψ U := by
  obtain ⟨Y,hY⟩ := exists_lip_smoothing hT
  obtain ⟨hi,hl,hi',hl'⟩ := hY.outer_pairings hT hd ht hv w hf hc hM hm
  obtain ⟨hj,hj',heq⟩ := id_directional_by_parts hf hc ha v w
  have hb' := le_of_tendsto (hl.neg.sub hl').abs (Eventually.of_forall fun j =>
    inner_test_defect he hp hs ht.inverse_hessian.2 hf hc ha hv hw hM hm hb (hY.C1 j) (hY.lip j))
  simp only [inner_sub_left, mul_sub]
  refine ⟨hi'.sub hj, ?_⟩
  rw [integral_sub hi hj', integral_sub hi' hj, heq, ← abs_neg]
  convert hb' using 2
  ring

end Crossing.Contact
end
