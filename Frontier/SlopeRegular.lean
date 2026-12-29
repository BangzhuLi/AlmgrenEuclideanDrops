module

public import Frontier.SlopeControl

@[expose] public section

/-! Compensated passage for a Lipschitz inverse, localized in slope
space. The target may have empty interior. -/
open Set Filter MeasureTheory Metric LiMath.Analysis
open MeasureTheory.Measure
open scoped Topology ContDiff NNReal ENNReal
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian Crossing.Alex
variable {n : ℕ} {K E : Set (Model.X n)} {p T q V : Model.X n → Model.X n}
  {φ Φ ψ β J g : Model.X n → ℝ} {H U : Model.X n → Model.X n →L[ℝ] Model.X n}
  {B R L : ℝ≥0} {C A M : ℝ}

variable {χ : Model.X n → ℝ} {P : Model.X n × Model.X n → Model.X n}
  {D Q : Model.X n →L[ℝ] Model.X n} {y z x e : Model.X n}
  {b s d : ℝ}

theorem SlopeControl.lip_pair (h : SlopeControl n B b s C)
    (hc : SlopeCut χ b s) (hm : 0 < M)
    (hP : ContDiff ℝ 1 P) (hp : ∀ a, ‖P a‖ ≤ M) (hp' : ∀ a, ‖fderiv ℝ P a‖ ≤ M)
    (he : Bornology.IsBounded E) (hf : Model.finitePerimeter E)
    (ht : TransportConclusion volume K E p φ Φ ψ H U L R)
    (hd : TransportDefect K E p Φ ψ H U β J)
    (hT : LipschitzWith B T) :
    CompensatedPair (volume.restrict E) (Model.perimeter E).toReal (C * M) ((n : ℝ) * M)
      (fun y => inverseCost (gradient ψ y) (U y))
      (fun y => slopeDiv χ P y (gradient ψ y) (T (gradient ψ y))
        (fderiv ℝ T (gradient ψ y)) (U y)) := by
  let : IsFiniteMeasure (volume.restrict E) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact he.measure_lt_top⟩
  obtain ⟨u,hs⟩ := convex_gradient_sequence ht.backward.1 ht.backward.2
  obtain ⟨Y,hY⟩ := exists_lip_smoothing hT
  let f := fun (Z : Model.X n → Model.X n) (y z : Model.X n)
    (Q : Model.X n →L[ℝ] Model.X n) => slopeDiv χ P y z (Z z) (fderiv ℝ Z z) Q
  have h₁ j i := h.smooth_pair hc hm hP hp hp' he hf (hY.C1 j) (hY.lip j)
    (smooth_gradient_C1 (hs.1 i).1)
    (fun y => (smooth_gradient_psd (hs.1 i).1 (hs.1 i).2.1 y).1)
    (fun y v => by rw [real_inner_comm]; exact (smooth_gradient_psd
      (hs.1 i).1 (hs.1 i).2.1 y).2 v)
  have h₂ (j : ℕ) : CompensatedPair (volume.restrict E) (Model.perimeter E).toReal
      (C * M) ((n : ℝ) * M) (fun y => inverseCost (gradient ψ y) (U y))
      (fun y => f (Y j) y (gradient ψ y) (U y)) := by
    refine CompensatedPair.limit (h₁ j) hd.inverse_integrable ?_
    filter_upwards [ae_restrict_of_ae ht.inverse_hessian.2] with y hy
    obtain ⟨h₃,h₄⟩ := hs.2 y (U y) hy
    refine ⟨((inverseCost_continuous _).tendsto _).comp (h₃.prodMk_nhds h₄),?_⟩
    exact slopeDiv_tendsto hc.smooth hP h₃ (((hY.C1 j).continuous.tendsto _).comp h₃)
      ((((hY.C1 j).continuous_fderiv one_ne_zero).tendsto _).comp h₃) h₄
  refine CompensatedPair.limit h₂ hd.inverse_integrable ?_
  filter_upwards [hY.target_ae ht hT] with y hy
  exact ⟨tendsto_const_nhds, slopeDiv_tendsto hc.smooth hP tendsto_const_nhds
    (hY.pointwise _) hy.2.1 tendsto_const_nhds⟩

end Crossing.Contact
end
