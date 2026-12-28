import Frontier.EffectiveDual
import Frontier.OpenBorelHessian
import Mathlib.Analysis.Convex.Measure

/-! Inverse transport via the genuine conjugate, even for unbounded
source and target and without any moment condition. -/
open Set Filter MeasureTheory MeasureTheory.Measure OAI.WeakMTWTransport
noncomputable section
namespace Crossing.Alex
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
  {ν σ : Measure X} {φ : X → ℝ} (μ : Measure X) [μ.IsAddHaarMeasure]

theorem dualDomain_ae_interior (ha : ν ≪ μ) (hb : σ ≪ μ)
    (hc : ConvexOn ℝ univ φ) (hpush : ν.map (gradient φ) = σ) :
    ∀ᵐ y ∂σ, y ∈ interior (dualDomain φ) := by
  have hf : ∀ᵐ y ∂μ, y ∉ frontier (dualDomain φ) := ae_iff.mpr
    (by simpa using (dualValue_convex φ).1.addHaar_frontier μ)
  have hf' := hf.filter_mono hb.ae_le
  rw [← hpush] at hf' ⊢
  have hm := (gradient_measurable φ).aemeasurable (μ := ν)
  apply (ae_map_iff hm isOpen_interior.measurableSet).mpr
  filter_upwards [differentiable_ac μ ha φ hc,ae_of_ae_map hm hf'] with u hu h
  by_contra hy
  exact h ⟨subset_closure (dualValue_support hc hu).1,hy⟩

theorem dualValue_pair (ha : ν ≪ μ) (hb : σ ≪ μ)
    (hc : ConvexOn ℝ univ φ) (hpush : ν.map (gradient φ) = σ) :
    (∀ᵐ y ∂σ, y ∈ interior (dualDomain φ)) ∧
    (∃ U : X → X →L[ℝ] X, Measurable U ∧ ∀ᵐ y ∂σ, HessianAt (dualValue φ) (U y) y) ∧
    σ.map (gradient (dualValue φ)) = ν ∧
    (∀ᵐ u ∂ν, gradient (dualValue φ) (gradient φ u) = u) ∧
    (∀ᵐ y ∂σ, gradient φ (gradient (dualValue φ) y) = y) := by
  have hi := dualDomain_ae_interior μ ha hb hc hpush
  obtain ⟨U,hU,hU'⟩ := ae_convex_hessian_on μ (dualValue_convex φ)
  have hess : ∀ᵐ y ∂σ, HessianAt (dualValue φ) (U y) y := by
    filter_upwards [hi,hU'.filter_mono hb.ae_le] with y hy h
    exact h hy
  refine ⟨hi,⟨U,hU,hess⟩,?_⟩
  rw [← hpush] at hi hess
  have hm := (gradient_measurable φ).aemeasurable (μ := ν)
  have hinv : ∀ᵐ u ∂ν, gradient (dualValue φ) (gradient φ u) = u := by
    filter_upwards [differentiable_ac μ ha φ hc,ae_of_ae_map hm hi,ae_of_ae_map hm hess]
      with u hu hy he
    exact dualValue_gradient hc hu hy he.1
  refine ⟨?_,hinv,?_⟩
  · rw [← hpush, Measure.map_map (gradient_measurable _) (gradient_measurable φ)]
    exact (Measure.map_congr (show gradient (dualValue φ) ∘ gradient φ =ᵐ[ν] id from hinv)).trans
      Measure.map_id
  · rw [← hpush]
    apply (ae_map_iff hm
      (measurableSet_eq_fun ((gradient_measurable φ).comp (gradient_measurable _))
        measurable_id)).mpr
    exact hinv.mono fun _ h => congrArg (gradient φ) h

end Crossing.Alex
end
