import Frontier.PerimeterLower
import LiMath.Measure.LowerBallHausdorff
import Frontier.ReducedVariation

/-! Two-sided comparison, with no assertion of optimal normalization. -/
open Set Filter MeasureTheory Metric
open scoped Topology ENNReal
noncomputable section
namespace Crossing.Contact

variable {n : ℕ} {E : Set (Model.X n)}

theorem reduced_Hausdorff_comparison (hn : 1 ≤ n) :
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∀ {E : Set (Model.X n)}, Model.finitePerimeter E →
      volume E ≠ ⊤ → ∀ T : Set (Model.X n),
        (indicatorGradient E).variation T ≤ ENNReal.ofReal C *
          Measure.hausdorffMeasure ((n-1:ℕ):ℝ) (T ∩ reducedBoundary E) ∧
        Measure.hausdorffMeasure ((n-1:ℕ):ℝ) (T ∩ reducedBoundary E) ≤
          ENNReal.ofReal D * (indicatorGradient E).variation T := by
  obtain ⟨C,hC,hu⟩ := perimeter_domination_reduced hn
  obtain ⟨c,hc,hl⟩ := perimeter_lower_density hn
  refine ⟨C,10^(n-1)/c,hC,by positivity,?_⟩
  intro E he hv T
  have h := isPerimeterNormal_outerNormal hn he hv
  let : IsFiniteMeasure (perimeterMeasure E) := ⟨h.localMass.total.trans_lt he.2⟩
  rw [indicatorGradient_variation hn he hv]
  exact ⟨hu he hv T,LiMath.Measure.BallHausdorff.hausdorff_inter_le_of_lower_ball_growth
    hc (hl he hv) T⟩

theorem reduced_Hausdorff_finite (hn : 1 ≤ n) (he : Model.finitePerimeter E)
    (hv : volume E ≠ ⊤) :
    Measure.hausdorffMeasure ((n-1:ℕ):ℝ) (reducedBoundary E) < ⊤ := by
  obtain ⟨_,_,_,_,hg⟩ := reduced_Hausdorff_comparison hn
  have h := (hg he hv univ).2
  rw [univ_inter,indicatorGradient_variation hn he hv,
    (isPerimeterNormal_outerNormal hn he hv).localMass.total] at h
  exact h.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top he.2)

theorem reduced_Hausdorff_ac (hn : 1 ≤ n) (he : Model.finitePerimeter E)
    (hv : volume E ≠ ⊤) :
    (Measure.hausdorffMeasure ((n-1:ℕ):ℝ)).restrict (reducedBoundary E) ≪
      (indicatorGradient E).variation := by
  obtain ⟨_,_,_,_,hg⟩ := reduced_Hausdorff_comparison hn
  intro T hT
  rw [Measure.restrict_apply' ((isPerimeterNormal_outerNormal hn he hv).borel he)]
  exact le_zero_iff.mp ((hg he hv T).2.trans (by rw [hT,mul_zero]))

end Crossing.Contact
end
