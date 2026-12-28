import Frontier.IndicatorGradient
import Frontier.ReducedGrowth
import Frontier.PerimeterTranslation

/-! The variational measure on the reduced boundary is independent
of the volume representative. This is not yet equality with surface measure. -/
open Set MeasureTheory Filter Metric LiMath.Analysis
open scoped Topology ENNReal
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {E : Set (Model.X n)}
  {μ : Measure (Model.X n)} {N : Model.X n → Model.X n} {x : Model.X n}

theorem IsPerimeterMeasure.reduced_variation (hn : 1 ≤ n)
    (he : Model.finitePerimeter E) (hv : volume E ≠ ⊤) (hμ : IsPerimeterMeasure E μ) :
    (indicatorGradient E).variation.restrict (reducedBoundary E) = μ := by
  rw [indicatorGradient_variation hn he hv,
    (isPerimeterNormal_outerNormal hn he hv).concentrated he,hμ.canonical he]

theorem reduced_variation_ac (hn : 1 ≤ n) (he : Model.finitePerimeter E)
    (hv : volume E ≠ ⊤) :
    (indicatorGradient E).variation ≪
      (Measure.hausdorffMeasure ((n-1:ℕ) : ℝ)).restrict (reducedBoundary E) := by
  have h := isPerimeterNormal_outerNormal hn he hv
  obtain ⟨_,_,hb⟩ := perimeter_domination_reduced hn
  rw [indicatorGradient_variation hn he hv]
  intro T hT
  rw [Measure.restrict_apply' (h.borel he)] at hT
  exact le_zero_iff.mp ((hb he hv T).trans (by rw [hT,mul_zero]))

theorem IsPerimeterNormal.congr_volume {F : Set (Model.X n)}
    (h : IsPerimeterNormal E μ N) (heq : E =ᵐ[volume] F) : IsPerimeterNormal F μ N := by
  have hr := Measure.restrict_congr_set heq
  refine ⟨?_,h.measurable,h.unit,?_⟩
  · intro O ho
    rw [h.localMass O ho]
    unfold Model.perimeterIn
    simp only [hr]
  · intro V hd hb hi
    rw [← hr]
    exact h.gauss V hd hb (by rwa [IntegrableOn,hr])

theorem reduced_congr_volume (hn : 1 ≤ n) (he : Model.finitePerimeter E)
    (hv : volume E ≠ ⊤) {F : Set (Model.X n)}
    (hf : Model.finitePerimeter F) (heq : E =ᵐ[volume] F) :
    reducedBoundary E = reducedBoundary F ∧ outerNormal E = outerNormal F ∧
      indicatorGradient E = indicatorGradient F := by
  have h := perimeterMeasure_normal hn he hv
  have g := h.congr_volume heq
  have hr := g.localMass.canonical hf
  have hb : reducedBoundary E = reducedBoundary F := (g.reduced hf).symm
  have ha (x : Model.X n) (r : ℝ) :
      (⨍ y in closedBall x r, polarField F y ∂perimeterMeasure E) =
      ⨍ y in closedBall x r, polarField E y ∂perimeterMeasure E :=
    average_congr (ae_restrict_of_ae (g.polar hf))
  have ho : outerNormal E = outerNormal F := by
    simp only [outerNormal,hb,hr,ha]
  exact ⟨hb,ho,by rw [indicatorGradient,indicatorGradient,hr,ho]⟩

theorem centered_reduced_variation (hn : 1 ≤ n)
    (he : Model.finitePerimeter E) (hv : volume E ≠ ⊤)
    (t : Model.X n) (hμ : IsPerimeterMeasure ((fun y => y-t) '' E) μ) :
    let F := (fun y => y-t) '' E
    (indicatorGradient F).variation.restrict (reducedBoundary F) = μ := by
  simp only [sub_eq_add_neg] at hμ ⊢
  apply IsPerimeterMeasure.reduced_variation hn _ _ hμ
  · exact ⟨(MeasurableEquiv.addRight (-t)).measurableEmbedding.measurableSet_image' he.1,
      by rw [perimeter_translation]; exact he.2⟩
  · have h := congrArg (fun ν : Measure (Model.X n) => ν univ)
      (volume_restrict_translation he.1 (-t))
    change ((volume.restrict E).map _) univ = (volume.restrict _) univ at h
    rw [Measure.map_apply (by fun_prop) MeasurableSet.univ,preimage_univ,
      Measure.restrict_apply_univ,Measure.restrict_apply_univ] at h
    exact h.symm.trans_ne hv

end Crossing.Contact
end
