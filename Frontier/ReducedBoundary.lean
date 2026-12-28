import Frontier.PerimeterNormal
import Frontier.ReducedBorel

/-! Canonical reduced boundary. The choices are eliminated by measure
uniqueness and invariance of all ball averages under a.e. equality. -/
open Set MeasureTheory Filter Metric LiMath.Analysis
open scoped Topology ENNReal
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {E : Set (Model.X n)}
  {μ : Measure (Model.X n)} {N : Model.X n → Model.X n} {x : Model.X n}

open scoped Classical

/-- Canonical Borel measure, used for finite-perimeter sets of finite volume. -/
def perimeterMeasure (E : Set (Model.X n)) : Measure (Model.X n) :=
  if h : ∃ ν, IsPerimeterMeasure E ν then h.choose else 0

theorem IsPerimeterMeasure.canonical (h : IsPerimeterMeasure E μ)
    (he : Model.finitePerimeter E) : perimeterMeasure E = μ := by
  have hx : ∃ ν, IsPerimeterMeasure E ν := ⟨_,h⟩
  rw [perimeterMeasure,dite_eq_left hx]
  exact hx.choose_spec.unique h he

/-- Auxiliary representative. Only ball averages use this choice. -/
def polarField (E : Set (Model.X n)) : Model.X n → Model.X n :=
  if h : ∃ F, IsPerimeterNormal E (perimeterMeasure E) F then h.choose else 0

theorem perimeterMeasure_normal (hn : 1 ≤ n) (he : Model.finitePerimeter E)
    (hv : volume E ≠ ⊤) : IsPerimeterNormal E (perimeterMeasure E) (polarField E) := by
  obtain ⟨ν,F,h⟩ := exists_perimeterNormal hn he hv
  have hx : ∃ G, IsPerimeterNormal E (perimeterMeasure E) G :=
    ⟨F,by rw [h.localMass.canonical he]; exact h⟩
  rw [polarField,dite_eq_left hx]
  exact hx.choose_spec

theorem IsPerimeterNormal.polar (h : IsPerimeterNormal E μ N)
    (he : Model.finitePerimeter E) : polarField E =ᵐ[μ] N := by
  have hx : ∃ G, IsPerimeterNormal E (perimeterMeasure E) G :=
    ⟨N,by rw [h.localMass.canonical he]; exact h⟩
  have hq := hx.choose_spec
  rw [polarField,dite_eq_left hx]
  apply IsPerimeterNormal.unique _ h he
  exact h.localMass.canonical he ▸ hq

/-- Support points with a unit limit of the averaged outward polar. -/
def reducedBoundary (E : Set (Model.X n)) : Set (Model.X n) :=
  reducedBoundaryOf (perimeterMeasure E) (polarField E)

theorem IsPerimeterNormal.reduced (h : IsPerimeterNormal E μ N)
    (he : Model.finitePerimeter E) : reducedBoundary E = reducedBoundaryOf μ N := by
  rw [reducedBoundary,h.localMass.canonical he,reducedBoundaryOf_congr (h.polar he)]

theorem IsPerimeterNormal.borel (h : IsPerimeterNormal E μ N)
    (he : Model.finitePerimeter E) : MeasurableSet (reducedBoundary E) := by
  let : IsFiniteMeasure μ := ⟨h.localMass.total.trans_lt he.2⟩
  rw [h.reduced he]
  exact measurableSet_reducedBoundaryOf h.measurable h.unit

theorem IsPerimeterNormal.concentrated (h : IsPerimeterNormal E μ N)
    (he : Model.finitePerimeter E) : μ.restrict (reducedBoundary E) = μ := by
  let : IsFiniteMeasure μ := ⟨h.localMass.total.trans_lt he.2⟩
  rw [h.reduced he]
  exact restrict_reducedBoundaryOf h.measurable h.unit

/-- At every reduced point, take the actual radial limit. Extend by zero. -/
def outerNormal (E : Set (Model.X n)) : Model.X n → Model.X n :=
  (reducedBoundary E).indicator fun x =>
    limUnder (𝓝[>] (0:ℝ)) (fun r => ⨍ y in closedBall x r, polarField E y ∂perimeterMeasure E)

theorem reduced_normal_limit (hx : x ∈ reducedBoundary E) :
    ‖outerNormal E x‖ = 1 ∧
    Tendsto (fun r => ⨍ y in closedBall x r, polarField E y ∂perimeterMeasure E)
      (𝓝[>] 0) (𝓝 (outerNormal E x)) := by
  obtain ⟨v,hv,hl⟩ := hx.2
  rw [outerNormal,indicator_of_mem hx,hl.limUnder_eq]
  exact ⟨hv,hl⟩

theorem IsPerimeterNormal.precise (h : IsPerimeterNormal E μ N)
    (he : Model.finitePerimeter E) (hx : x ∈ reducedBoundary E) :
    ‖outerNormal E x‖ = 1 ∧
      Tendsto (fun r => ⨍ y in closedBall x r, N y ∂μ) (𝓝[>] 0) (𝓝 (outerNormal E x)) := by
  obtain ⟨hu,hl⟩ := reduced_normal_limit hx
  rw [h.localMass.canonical he] at hl
  exact ⟨hu,hl.congr' (Eventually.of_forall fun _ =>
    average_congr (ae_restrict_of_ae (h.polar he)))⟩

theorem IsPerimeterNormal.ae_precise (h : IsPerimeterNormal E μ N)
    (he : Model.finitePerimeter E) : outerNormal E =ᵐ[μ] N := by
  let : IsFiniteMeasure μ := ⟨h.localMass.total.trans_lt he.2⟩
  filter_upwards [reduced_ball_ae h.measurable h.unit] with y hy
  exact tendsto_nhds_unique (h.precise he (by rw [h.reduced he]; exact hy.1)).2 hy.2.1

theorem IsPerimeterNormal.measurable_precise (h : IsPerimeterNormal E μ N)
    (he : Model.finitePerimeter E) : Measurable (outerNormal E) := by
  let : IsFiniteMeasure μ := ⟨h.localMass.total.trans_lt he.2⟩
  let A (r : ℝ) := (reducedBoundary E).indicator fun x => ⨍ y in closedBall x r, N y ∂μ
  apply measurable_of_tendsto_metrizable' (f := A) (𝓝[>] 0)
    (fun r => (reduced_ball_mean_measurable h.measurable r μ).indicator (h.borel he))
  rw [tendsto_pi_nhds]
  intro y
  by_cases hy : y ∈ reducedBoundary E
  · simpa only [A,indicator_of_mem hy] using (h.precise he hy).2
  · simp only [A,outerNormal,indicator_of_notMem hy]
    exact tendsto_const_nhds

theorem isPerimeterNormal_outerNormal (hn : 1 ≤ n) (he : Model.finitePerimeter E)
    (hv : volume E ≠ ⊤) : IsPerimeterNormal E (perimeterMeasure E) (outerNormal E) := by
  have h := perimeterMeasure_normal hn he hv
  have hu := h.ae_precise he
  refine ⟨h.localMass,h.measurable_precise he,?_,?_⟩
  · filter_upwards [hu,h.unit] with y hy hy'
    exact (congrArg norm hy).trans hy'
  · intro W hw hb hi
    rw [h.gauss W hw hb hi]
    exact integral_congr_ae (hu.symm.mono fun z hz => congrArg (fun a => inner ℝ a (W z)) hz)

/-- Gauss-Green on the reduced boundary for the variational perimeter
measure. Identification with normalized Hausdorff measure is separate. -/
theorem gauss_reduced_perimeter (hn : 1 ≤ n) (he : Model.finitePerimeter E)
    (hv : volume E ≠ ⊤) {V : Model.X n → Model.X n} (hd : ContDiff ℝ 1 V)
    (hb : ∃ B, ∀ y, ‖V y‖ ≤ B) (hi : IntegrableOn (traceDiv V) E volume) :
    (∫ y in E, traceDiv V y) =
      ∫ y in reducedBoundary E, inner ℝ (outerNormal E y) (V y) ∂perimeterMeasure E := by
  have h := isPerimeterNormal_outerNormal hn he hv
  rw [h.concentrated he,h.gauss V hd hb hi]

end Crossing.Contact
end
