import Frontier.HausdorffComparison
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-! Positive density and Lebesgue differentiation on the reduced
boundary. The reference measure is *unnormalized* Hausdorff measure. -/
open Set MeasureTheory Filter Metric LiMath.Analysis
open scoped Topology ENNReal
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {E : Set (Model.X n)}
  {μ : Measure (Model.X n)} {N : Model.X n → Model.X n} {x : Model.X n}

def rawReducedMeasure (E : Set (Model.X n)) : Measure (Model.X n) :=
  (Measure.hausdorffMeasure ((n-1:ℕ):ℝ)).restrict (reducedBoundary E)

def reducedDensity (E : Set (Model.X n)) : Model.X n → ℝ≥0∞ :=
  (indicatorGradient E).variation.rnDeriv (rawReducedMeasure E)

theorem rawReduced_finite (hn : 1 ≤ n) (he : Model.finitePerimeter E) (hv : volume E ≠ ⊤) :
    IsFiniteMeasure (rawReducedMeasure E) :=
  ⟨by rw [rawReducedMeasure,Measure.restrict_apply_univ]; exact reduced_Hausdorff_finite hn he hv⟩

theorem gradientVariation_finite (hn : 1 ≤ n) (he : Model.finitePerimeter E)
    (hv : volume E ≠ ⊤) : IsFiniteMeasure (indicatorGradient E).variation := by
  rw [indicatorGradient_variation hn he hv]
  exact ⟨(isPerimeterNormal_outerNormal hn he hv).localMass.total.trans_lt he.2⟩

theorem reduced_density_characterization (hn : 1 ≤ n) (he : Model.finitePerimeter E)
    (hv : volume E ≠ ⊤) :
    Measurable (reducedDensity E) ∧
    (rawReducedMeasure E).withDensity (reducedDensity E) = (indicatorGradient E).variation ∧
    ∀ᵐ x ∂rawReducedMeasure E, 0 < reducedDensity E x ∧ reducedDensity E x < ⊤ ∧
      Tendsto (fun r => (indicatorGradient E).variation (closedBall x r) /
        rawReducedMeasure E (closedBall x r)) (𝓝[>] 0) (𝓝 (reducedDensity E x)) := by
  let : IsFiniteMeasure (rawReducedMeasure E) := rawReduced_finite hn he hv
  let : IsFiniteMeasure (indicatorGradient E).variation := gradientVariation_finite hn he hv
  let : Measure.HaveLebesgueDecomposition (indicatorGradient E).variation (rawReducedMeasure E) :=
    Measure.haveLebesgueDecomposition_of_finiteMeasure
  have hf : (indicatorGradient E).variation ≪ rawReducedMeasure E :=
    reduced_variation_ac hn he hv
  have hb : rawReducedMeasure E ≪ (indicatorGradient E).variation :=
    reduced_Hausdorff_ac hn he hv
  refine ⟨Measure.measurable_rnDeriv _ _,Measure.withDensity_rnDeriv_eq _ _ hf,?_⟩
  filter_upwards [hb.ae_le (Measure.rnDeriv_pos hf),
    Measure.rnDeriv_lt_top (indicatorGradient E).variation (rawReducedMeasure E),
    (Besicovitch.vitaliFamily (rawReducedMeasure E)).ae_tendsto_rnDeriv
      (indicatorGradient E).variation] with x hx hy hz
  exact ⟨hx,hy,hz.comp (Besicovitch.tendsto_filterAt _ _)⟩

theorem reduced_integral_density (hn : 1 ≤ n) (he : Model.finitePerimeter E)
    (hv : volume E ≠ ⊤) (f : Model.X n → ℝ) :
    (∫ y in reducedBoundary E, f y ∂(indicatorGradient E).variation) =
      ∫ y in reducedBoundary E, (reducedDensity E y).toReal * f y
        ∂Measure.hausdorffMeasure ((n-1:ℕ):ℝ) := by
  have h := isPerimeterNormal_outerNormal hn he hv
  obtain ⟨hm,heq,ha⟩ := reduced_density_characterization hn he hv
  have hC : (indicatorGradient E).variation.restrict (reducedBoundary E) =
      (indicatorGradient E).variation := by
    rw [indicatorGradient_variation hn he hv,h.concentrated he]
  rw [hC,← heq,integral_withDensity_eq_integral_toReal_smul hm (ha.mono fun _ hx => hx.2.1)]
  rfl

theorem reduced_equality_iff_density (hn : 1 ≤ n) (he : Model.finitePerimeter E)
    (hv : volume E ≠ ⊤) (c : ℝ≥0∞) :
    (indicatorGradient E).variation = c • rawReducedMeasure E ↔
      reducedDensity E =ᵐ[rawReducedMeasure E] fun _ => c := by
  let : IsFiniteMeasure (indicatorGradient E).variation := gradientVariation_finite hn he hv
  obtain ⟨hm,heq,_⟩ := reduced_density_characterization hn he hv
  have hi : ∫⁻ x, reducedDensity E x ∂rawReducedMeasure E ≠ ⊤ := by
    have ht := withDensity_apply (μ := rawReducedMeasure E) (f := reducedDensity E)
      MeasurableSet.univ
    rw [Measure.restrict_univ,heq] at ht
    rw [← ht]
    exact measure_ne_top _ _
  rw [← heq,← withDensity_const]
  exact withDensity_eq_iff hm.aemeasurable aemeasurable_const hi

end Crossing.Contact
end
