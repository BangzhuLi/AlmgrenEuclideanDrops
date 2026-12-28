import Frontier.PerimeterMeasure
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import Mathlib.MeasureTheory.Covering.Differentiation
import Mathlib.MeasureTheory.Measure.Support

/-! The unit polar has a precise representative at perimeter-a.e. point.
The centered balls have arbitrary positive real radii. The underlying
measure need not be doubling or absolutely continuous. -/
open Set Filter MeasureTheory Metric
open scoped Topology ENNReal MeasureTheory
noncomputable section
namespace Crossing.Contact

variable {n : ℕ} {μ : Measure (Model.X n)} [IsFiniteMeasure μ]
    {N : Model.X n → Model.X n} {x : Model.X n}

/-- A boundary defined through the polar vector measure. Positivity
of all open balls is membership of the support. The closed-ball
average is a quotient of the vector mass by its scalar mass. -/
def reducedBoundaryOf (μ : Measure (Model.X n)) (N : Model.X n → Model.X n) :
    Set (Model.X n) :=
  {x | (∀ r : ℝ, 0 < r → 0 < μ (ball x r)) ∧
    ∃ v : Model.X n, ‖v‖ = 1 ∧
      Tendsto (fun r => ⨍ y in closedBall x r, N y ∂μ) (𝓝[>] 0) (𝓝 v)}

omit [IsFiniteMeasure μ] in
theorem reduced_ball_support_iff :
    (∀ r : ℝ, 0 < r → 0 < μ (ball x r)) ↔ x ∈ μ.support := by
  rw [Measure.mem_support_iff_forall]
  refine ⟨fun h s hs => ?_,fun h r hr => h _ (ball_mem_nhds x hr)⟩
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp hs
  exact (h r hr).trans_le (measure_mono hb)

theorem reduced_normal_integrable (hN : Measurable N) (hu : ∀ᵐ x ∂μ, ‖N x‖ = 1) :
    Integrable N μ :=
  Integrable.of_bound hN.aestronglyMeasurable 1 (hu.mono fun _ h => h.le)

/-- Differentiation for an arbitrary finite measure in the finite
dimensional ambient space, as opposed to volume differentiation. -/
theorem reduced_ball_ae (hN : Measurable N) (hu : ∀ᵐ x ∂μ, ‖N x‖ = 1) :
    ∀ᵐ x ∂μ, x ∈ reducedBoundaryOf μ N ∧
      Tendsto (fun r => ⨍ y in closedBall x r, N y ∂μ) (𝓝[>] 0) (𝓝 (N x)) ∧
      Tendsto (fun r => ⨍ y in closedBall x r, ‖N y - N x‖ ∂μ) (𝓝[>] 0) (𝓝 0) := by
  let v := Besicovitch.vitaliFamily μ
  have hi := (reduced_normal_integrable hN hu).locallyIntegrable
  filter_upwards [Measure.support_mem_ae (μ := μ),hu,v.ae_tendsto_average hi,
    v.ae_tendsto_average_norm_sub hi] with x hx hunit ha hd
  have hb := Besicovitch.tendsto_filterAt μ x
  exact ⟨⟨reduced_ball_support_iff.mpr hx,N x,hunit,ha.comp hb⟩,ha.comp hb,hd.comp hb⟩

end Crossing.Contact
end
