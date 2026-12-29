module

public import Frontier.SignedDefect
public import Frontier.DirectionParts
public import Frontier.DirectionalLimit

@[expose] public section

/-! Remove the mollification of the backward potential with a fixed smooth outer field. -/
open Set Filter MeasureTheory MeasureTheory.Measure Metric
open scoped Topology NNReal ENNReal
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian Crossing.Alex

variable {n : ℕ} {K E : Set (Model.X n)} {p T : Model.X n → Model.X n}
    {φ Φ ψ β J f : Model.X n → ℝ} {H U : Model.X n → Model.X n →L[ℝ] Model.X n}
    {B C R : ℝ≥0} {Y : ℕ → Model.X n → Model.X n} {v w : Model.X n} {M L : ℝ}

theorem inner_test_defect (he : Bornology.IsBounded E) (hp : Model.finitePerimeter E)
    {u : ℕ → Model.X n → ℝ} (hs : GradientSequence ψ C u)
    (hu : ∀ᵐ y ∂volume, HessianAt ψ (U y) y)
    (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) (ha : tsupport f ⊆ interior E)
    (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1)
    (hM : 0 ≤ M) (hm : ∀ y, |f y| ≤ M)
    (hb : ∀ i y, f y ≠ 0 → ‖gradient (u i) y‖ ≤ L)
    (hT : ContDiff ℝ 1 T) (ht : LipschitzWith B T) :
    |-(∫ y in E, fderiv ℝ f y v * inner ℝ (T (gradient ψ y)) w) -
      (∫ y in E, f y * inner ℝ (fderiv ℝ T (gradient ψ y) (U y v)) w)| ≤
      M * (B : ℝ) * W L ^ 3 * inverseLoss E ψ U := by
  have hi i := comp_directional_by_parts hf hc ha hT (smooth_gradient_C1 (hs.1 i).1) v w
  have lim := directional_test_limit (E := E) (Y := fun i y => T (gradient (u i) y))
    (T := fun y => T (gradient ψ y)) hf hc v w
    (fun i => ht.continuous.measurable.comp (gradient_measurable (u i)))
    (fun i y => lip_bound_at_zero ht (gradient_norm_le_lip (hs.1 i).2.2 y))
    ((ae_restrict_of_ae hu).mono (fun y hy => (ht.continuous.tendsto _).comp (hs.2 y (U y) hy).1))
  refine (localized_signed_defect (T := fderiv ℝ T) he hp hs hu hv hw hM B.2 hm hb
    (hT.continuous_fderiv one_ne_zero) (fun _ => norm_fderiv_le_of_lipschitz ℝ ht)
    (fun i => (hi i).1) ?_).2
  exact lim.2.neg.congr' (Eventually.of_forall fun i => (hi i).2.2.symm)

end Crossing.Contact
end
