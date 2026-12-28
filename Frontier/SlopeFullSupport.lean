import Frontier.SlopeSurjective

/-! Full support of the actual unregularized McCann source measure. -/
open Set Filter MeasureTheory MeasureTheory.Measure Metric
open scoped Topology NNReal
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian
variable {n : ℕ} {K : Set (Model.X n)} {u : Model.X n → Model.X n} {L : ℝ≥0}

theorem interior_slope_open_positive (hn : 1 ≤ n) (hk : Model.body K)
    (hu : Supports (envelope K) u K) (hl : LipschitzOnWith L u K)
    (hc : StrictConvex ℝ K) :
    ((volume.restrict K).map (slope (envelope K) u 0)).IsOpenPosMeasure := by
  let p := slope (envelope K) u 0
  have hm : AEMeasurable p (volume.restrict K) := (interior_slope_geometry hn hk hu hl).2.1
  have hp : ContinuousOn p (interior K) := (interior_height_data hn hk hu hl).2.2.2.1
  constructor
  rintro U ho ⟨z,hz⟩
  obtain ⟨x,hx,hxz⟩ := interior_slope_surjective hn hk hu hl hc z
  have hU : U ∈ 𝓝 (p x) := ho.mem_nhds (by change p x = z at hxz; rwa [hxz])
  have hpre : p ⁻¹' U ∈ 𝓝 x := (hp.continuousAt (isOpen_interior.mem_nhds hx)) hU
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp
    (inter_mem hpre (mem_interior_iff_mem_nhds.mp hx))
  rw [Measure.map_apply_of_aemeasurable hm ho.measurableSet,
      Measure.restrict_apply' hk.1.measurableSet]
  exact ((measure_ball_pos volume x hr).trans_le (measure_mono hr')).ne'

theorem interior_slope_support_eq_univ (hn : 1 ≤ n) (hk : Model.body K)
    (hu : Supports (envelope K) u K) (hl : LipschitzOnWith L u K)
    (hc : StrictConvex ℝ K) :
    ((volume.restrict K).map (slope (envelope K) u 0)).support = univ := by
  let := interior_slope_open_positive hn hk hu hl hc
  exact Measure.support_eq_univ

end Crossing.Contact
end
