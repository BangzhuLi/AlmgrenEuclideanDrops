import Frontier.ReducedBoundary
import Frontier.PolarVariation
import Frontier.ReducedOpenBall

/-! Vector measure of the indicator derivative with sign tested
against all compactly supported scalar fields. -/
open Set MeasureTheory Filter Metric LiMath.Analysis
open scoped Topology ENNReal
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {E : Set (Model.X n)}
  {μ : Measure (Model.X n)} {N : Model.X n → Model.X n} {x : Model.X n}

/-- Minus the exterior polar times the variational perimeter measure. -/
def indicatorGradient (E : Set (Model.X n)) : VectorMeasure (Model.X n) (Model.X n) :=
  (perimeterMeasure E).withDensityᵥ fun x => -outerNormal E x

theorem indicatorGradient_variation (hn : 1 ≤ n) (he : Model.finitePerimeter E)
    (hv : volume E ≠ ⊤) : (indicatorGradient E).variation = perimeterMeasure E := by
  have h := isPerimeterNormal_outerNormal hn he hv
  let : IsFiniteMeasure (perimeterMeasure E) := ⟨h.localMass.total.trans_lt he.2⟩
  exact polar_variation h.measurable h.unit

theorem indicatorGradient_apply (hn : 1 ≤ n) (he : Model.finitePerimeter E)
    (hv : volume E ≠ ⊤) {S : Set (Model.X n)} (hs : MeasurableSet S) :
    indicatorGradient E S = -(∫ y in S, outerNormal E y ∂perimeterMeasure E) := by
  have h := isPerimeterNormal_outerNormal hn he hv
  let : IsFiniteMeasure (perimeterMeasure E) := ⟨h.localMass.total.trans_lt he.2⟩
  exact polar_apply h.measurable h.unit hs

/-- The density defining the vector measure has precisely the weak
derivative pairing, in every direction, including nonunit directions. -/
theorem indicatorGradient_test (hn : 1 ≤ n) (he : Model.finitePerimeter E)
    (hv : volume E ≠ ⊤) {f : Model.X n → ℝ} (hf : ContDiff ℝ 1 f)
    (hc : HasCompactSupport f) (a : Model.X n) :
    (∫ y, f y * inner ℝ a (-outerNormal E y) ∂perimeterMeasure E) =
      -(∫ y in E, fderiv ℝ f y a) := by
  let V := fun y => f y • a
  have hd : ContDiff ℝ 1 V := hf.smul contDiff_const
  have hk : HasCompactSupport V := hc.smul_right
  have hdiv : traceDiv V = fun y => fderiv ℝ f y a := by
    funext y
    unfold V traceDiv
    rw [((hf.differentiable one_ne_zero y).hasFDerivAt.smul_const a).fderiv]
    exact LinearMap.trace_smulRight (fderiv ℝ f y).toLinearMap a
  let L : (Model.X n →L[ℝ] Model.X n) → ℝ :=
    fun A => LinearMap.trace ℝ (Model.X n) A.toLinearMap
  have hz : L 0 = 0 := by simp [L]
  have hh : HasCompactSupport (traceDiv V) := (hk.fderiv ℝ).comp_left hz
  have hi := ((traceDiv_continuous_C1 hd).integrable_of_hasCompactSupport
    (μ := volume) hh).integrableOn (s := E)
  rw [← hdiv,(isPerimeterNormal_outerNormal hn he hv).gauss V hd
    (hk.exists_bound_of_continuous hd.continuous) hi,← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [V,inner_neg_right,mul_neg,real_inner_smul_right,real_inner_comm a]

/-- Open-ball ratio of vector mass to total variation in the exterior sign. -/
def exteriorRatio (E : Set (Model.X n)) (x : Model.X n) (r : ℝ) : Model.X n :=
  ((indicatorGradient E).variation.real (ball x r))⁻¹ • (-indicatorGradient E (ball x r))

theorem exteriorRatio_open_average (hn : 1 ≤ n) (he : Model.finitePerimeter E)
    (hv : volume E ≠ ⊤) (x : Model.X n) (r : ℝ) :
    exteriorRatio E x r = ⨍ y in ball x r, outerNormal E y ∂perimeterMeasure E := by
  rw [exteriorRatio,indicatorGradient_variation hn he hv,
    indicatorGradient_apply hn he hv measurableSet_ball,neg_neg,setAverage_eq]

theorem mem_reducedBoundary_iff_ratio (hn : 1 ≤ n) (he : Model.finitePerimeter E)
    (hv : volume E ≠ ⊤) :
    x ∈ reducedBoundary E ↔ x ∈ (indicatorGradient E).variation.support ∧
      ∃ v : Model.X n, ‖v‖ = 1 ∧ Tendsto (exteriorRatio E x) (𝓝[>] 0) (𝓝 v) := by
  have h := isPerimeterNormal_outerNormal hn he hv
  let : IsFiniteMeasure (perimeterMeasure E) := ⟨h.localMass.total.trans_lt he.2⟩
  have hi := reduced_normal_integrable h.measurable h.unit
  have heq : exteriorRatio E x = fun r => ⨍ y in ball x r, outerNormal E y ∂perimeterMeasure E :=
    funext (exteriorRatio_open_average hn he hv x)
  rw [h.reduced he,mem_reducedBoundaryOf_iff_open hi,indicatorGradient_variation hn he hv,
    reduced_ball_support_iff,heq]

theorem exteriorRatio_limit (hn : 1 ≤ n) (he : Model.finitePerimeter E)
    (hv : volume E ≠ ⊤) (hx : x ∈ reducedBoundary E) :
    Tendsto (exteriorRatio E x) (𝓝[>] 0) (𝓝 (outerNormal E x)) := by
  have h := isPerimeterNormal_outerNormal hn he hv
  let : IsFiniteMeasure (perimeterMeasure E) := ⟨h.localMass.total.trans_lt he.2⟩
  have hi := reduced_normal_integrable h.measurable h.unit
  have hs : x ∈ (perimeterMeasure E).support := reduced_ball_support_iff.mp hx.1
  have ha := (reduced_average_closed_iff_open hi hs _).mp (h.precise he hx).2
  exact ha.congr fun r => (exteriorRatio_open_average hn he hv x r).symm

end Crossing.Contact
end
