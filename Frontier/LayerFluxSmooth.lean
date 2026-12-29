module

public import Frontier.LayerFluxFatou
public import Frontier.LayerFluxJet
public import Frontier.InverseMargin

@[expose] public section

/-! A variational perimeter test for a global flux on a bounded target.
The test need not be compactly supported and the target need not be open. -/
open Set Filter Metric MeasureTheory LiMath.Analysis
open scoped Topology ContDiff NNReal ENNReal
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian Crossing.Alex
variable {n : ℕ} {K E : Set (Model.X n)}
  {V q p : Model.X n → Model.X n} {τ s ψ φ Φ β J : Model.X n → ℝ}
  {H U : Model.X n → Model.X n →L[ℝ] Model.X n} {L R : ℝ≥0}
  {y z : Model.X n} {A B C w : ℝ} {D : Model.X n →L[ℝ] ℝ}
  {Q : Model.X n →L[ℝ] Model.X n}

theorem integral_traceDiv_le_scaled (he : Bornology.IsBounded E) (hf : Model.finitePerimeter E)
    (hV : ContDiff ℝ 1 V) (hC : 0 < C) (hb : ∀ x, ‖V x‖ ≤ C) :
    (∫ y in E, traceDiv V y) ≤ C * (Model.perimeter E).toReal := by
  have hn (x) : ‖(C⁻¹ • V) x‖ ≤ 1 := by
    rw [Pi.smul_apply,norm_smul_of_nonneg (inv_pos.mpr hC).le,inv_mul_le_iff₀ hC,mul_one]
    exact hb x
  have h := integral_traceDiv_le_perimeter (V := C⁻¹ • V) he hf (hV.const_smul (C⁻¹)) hn
  have heq : traceDiv (C⁻¹ • V) = fun y => C⁻¹ * traceDiv V y := by
    funext x
    unfold traceDiv
    rw [fderiv_const_smul (hV.differentiable one_ne_zero x),
      ContinuousLinearMap.toLinearMap_smul,map_smul,smul_eq_mul]
  rw [heq,integral_const_mul] at h
  exact (inv_mul_le_iff₀ hC).mp h

theorem layer_flux_smooth (he : Bornology.IsBounded E) (hf : Model.finitePerimeter E)
    (hV : ContDiff ℝ 1 V) (hb : ∀ y, ‖V y‖ ≤ (τ y)^2)
    (ht : ContDiff ℝ 1 τ) (hA : 0 < A) (ht₀ : ∀ y, |τ y| ≤ A)
    (ht₁ : ∀ y, ‖fderiv ℝ τ y‖ ≤ A)
    (hs : ContDiff ℝ 1 s) (hs₀ : ∀ z, |s z| ≤ A * (1 - ‖normal z‖^2))
    (hs₁ : ∀ z (Q : Model.X n →L[ℝ] Model.X n), Q.toLinearMap.IsSymmetric →
      (∀ v, 0 ≤ inner ℝ (Q v) v) →
      |fderiv ℝ s z (Q (normal z))| ≤ A * inverseCost z Q)
    (hq : ContDiff ℝ 1 q) (hQ : ∀ y, (fderiv ℝ q y).toLinearMap.IsSymmetric)
    (hp : ∀ y v, 0 ≤ inner ℝ (fderiv ℝ q y v) v) :
    LayerFluxPair (volume.restrict E) (Model.perimeter E).toReal (8*A^2) (4*A^2)
      (∫ y in E, traceDiv V y) (fun y => inverseCost (q y) (fderiv ℝ q y))
      (fun y => layerFluxDensity τ y (q y) (s (q y)) (fderiv ℝ s (q y)) (fderiv ℝ q y)) := by
  let C := 8*A^2
  let W := fun y => (C-(τ y-s (q y))^2) • normal (q y)
  have hW : ContDiff ℝ 1 W :=
    (contDiff_const.sub ((ht.sub (hs.comp hq)).pow 2)).smul (normal_C1.comp hq)
  have hn (y) : ‖(V + W) y‖ ≤ C :=
    layer_budget_norm (norm_normal_lt_one _).le (hb y) (ht₀ y) (hs₀ (q y)) le_rfl
  have hle := integral_traceDiv_le_scaled (V := V + W) he hf (hV.add hW) (by unfold C; positivity) hn
  have hi {Z : Model.X n → Model.X n} (hZ : ContDiff ℝ 1 Z) :
      IntegrableOn (traceDiv Z) E volume :=
    ((traceDiv_continuous_C1 hZ).continuousOn.integrableOn_compact
      he.isCompact_closure).mono_set subset_closure
  have hsum : traceDiv (V + W) = fun y => traceDiv V y + traceDiv W y := by
    funext y
    unfold traceDiv
    rw [fderiv_add (hV.differentiable one_ne_zero y) (hW.differentiable one_ne_zero y),
      ContinuousLinearMap.toLinearMap_add,map_add]
  rw [hsum,integral_add (hi hV) (hi hW)] at hle
  have hI := (inverse_test_integral he hf hq
    (Eventually.of_forall (fun y => ⟨hQ y,hp y⟩))).1
  have heq : (fun y => layerFluxDensity τ y (q y) (s (q y))
      (fderiv ℝ s (q y)) (fderiv ℝ q y)) =
      fun y => C * inverseCost (q y) (fderiv ℝ q y) - traceDiv W y := by
    funext y
    rw [show traceDiv W y = _ from layerFluxDensity_eq ht hs hq C y,sub_sub_cancel]
  refine ⟨hI,?_,Eventually.of_forall (fun y =>
    layerFluxDensity_le (ht₀ y) (ht₁ y) (hs₀ _) (hs₁ _ _ (hQ y) (hp y))
      (inverse_cost_positive (hQ y) (hp y))),?_⟩
  · rw [heq]
    exact (hI.const_mul C).sub (hi hW)
  rw [heq,integral_sub (hI.const_mul C) (hi hW),integral_const_mul]
  unfold C at *
  linarith only [hle]

end Crossing.Contact
end
