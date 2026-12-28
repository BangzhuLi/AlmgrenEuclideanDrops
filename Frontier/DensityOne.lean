import Frontier.LocalKernel

/-! Pointwise limits of averaging kernels in the inverse perimeter test. -/
open Set Filter Metric MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {E : Set (Model.X n)} {x w : Model.X n} {r δ ε L : ℝ}
    {k : Model.X n → ℝ}

/-- Volume density one, with all positive radii tending to zero. -/
def volumeDensityOne (E : Set (Model.X n)) : Set (Model.X n) :=
  {x | Tendsto (fun r : ℝ => volume (E ∩ closedBall x r) / volume (closedBall x r))
    (𝓝[>] 0) (𝓝 1)}

theorem ae_volumeDensityOne (E : Set (Model.X n)) :
    ∀ᵐ x ∂volume.restrict E, x ∈ volumeDensityOne E := by
  filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_measure_inter_div volume E 1] with x hx
  exact hx (fun _ => x) (fun r : ℝ => r) tendsto_id (by
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact mem_closedBall_self (by simpa using (show 0 < r from hr).le))

theorem density_one_complement (he : MeasurableSet E) (hx : x ∈ volumeDensityOne E) :
    Tendsto (fun r : ℝ => volume.real (closedBall x r ∩ Eᶜ) / r^n) (𝓝[>] 0) (𝓝 0) := by
  let b := volume.real (ball (0 : Model.X n) 1)
  have hb : 0 < b := ENNReal.toReal_pos (measure_ball_pos _ _ one_pos).ne'
    ((measure_mono ball_subset_closedBall).trans_lt (isCompact_closedBall _ _).measure_lt_top).ne
  have ht := (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp
    (show Tendsto (fun r : ℝ => volume (E ∩ closedBall x r) / volume (closedBall x r))
      (𝓝[>] 0) (𝓝 1) from hx)
  have h := (ht.const_mul b).const_sub b
  rw [ENNReal.toReal_one,mul_one,sub_self] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  change 0 < r at hr
  have hB : volume.real (closedBall x r) = r^n * b := by
    rw [Measure.addHaar_real_closedBall volume x hr.le,finrank_euclideanSpace_fin]
  have hE : closedBall x r ∩ Eᶜ = closedBall x r \ (E ∩ closedBall x r) := by
    ext; simp
  rw [hE,measureReal_sdiff inter_subset_right (he.inter measurableSet_closedBall)
    (isCompact_closedBall _ _).measure_ne_top,hB]
  simp only [Function.comp_apply,ENNReal.toReal_div]
  change b - b * (volume.real (E ∩ closedBall x r) / volume.real (closedBall x r)) = _
  rw [hB]
  field_simp

end Crossing.Contact
end
