module

public import Frontier.LocalDerivative

@[expose] public section

/-! Signed losses for localized tests. -/
open Set Filter MeasureTheory Metric LiMath.Analysis
open MeasureTheory.Measure
open scoped Topology ContDiff NNReal ENNReal Pointwise
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K : Set (Model.X n)} {p u x : Model.X n} {r t b : ℝ}
variable {g : Model.X n → ℝ} {v a : ℝ}

variable {E A D : Set (Model.X n)} {y : Model.X n} {ε d B τ : ℝ}
open Crossing.Jacobian Crossing.Alex

theorem signed_defect_of_inverse (he : Bornology.IsBounded E) (hf : Model.finitePerimeter E)
    {L : ℝ≥0} {u : ℕ → Model.X n → ℝ} (hs : GradientSequence g L u)
    {U : Model.X n → Model.X n →L[ℝ] Model.X n} (hu : ∀ᵐ z ∂volume, HessianAt g (U z) z)
    {C : ℝ} (hC : 0 ≤ C) {F : ℕ → Model.X n → ℝ} {f : Model.X n → ℝ}
    (hmeas : ∀ j, IntegrableOn (F j) E volume)
    (hb : ∀ j z, |F j z| ≤ C * inverseCost (gradient (u j) z) (fderiv ℝ (gradient (u j)) z))
    (ha : Tendsto (fun j => ∫ z in E, F j z) atTop (𝓝 a))
    (ht : ∀ᵐ z ∂volume.restrict E, Tendsto (fun j => F j z) atTop (𝓝 (f z))) :
    IntegrableOn f E volume ∧ |a - (∫ z in E, f z)| ≤ C * inverseLoss E g U := by
  have hpsd j z := smooth_gradient_psd (hs.1 j).1 (hs.1 j).2.1 z
  have hpos j z t : 0 ≤ inner ℝ (fderiv ℝ (gradient (u j)) z t) t := by
    rw [real_inner_comm]; exact (hpsd j z).2 t
  have hi j := inverse_test_integral he hf (smooth_gradient_C1 (hs.1 j).1)
    (Eventually.of_forall fun z => ⟨(hpsd j z).1,hpos j z⟩)
  have hlim : ∀ᵐ z ∂volume.restrict E, Tendsto (fun j => gradient (u j) z) atTop
      (𝓝 (gradient g z)) ∧ Tendsto (fun j => fderiv ℝ (gradient (u j)) z) atTop
      (𝓝 (U z)) := ae_restrict_of_ae (hu.mono fun z hz => hs.2 z (U z) hz)
  have hint := (inverse_perimeter_limit he hf
    (fun j => smooth_gradient_C1 (hs.1 j).1)
    (fun j => Eventually.of_forall fun z => ⟨(hpsd j z).1,hpos j z⟩) hlim).1
  refine dominated_fatou_defect (μ := volume.restrict E) (P := (Model.perimeter E).toReal)
    (H := fun j z => inverseCost (gradient (u j) z) (fderiv ℝ (gradient (u j)) z))
    (h := fun z => inverseCost (gradient g z) (U z))
    hC (fun j => (hi j).1) hint (fun j => (hi j).2.2) hmeas
    (fun j => Eventually.of_forall (hb j)) ha ?_
  filter_upwards [hlim,ht] with z hz htz
  exact ⟨((inverseCost_continuous _).tendsto _).comp (hz.1.prodMk_nhds hz.2),htz⟩


end Crossing.Contact
end
