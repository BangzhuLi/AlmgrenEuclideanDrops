import Frontier.SurfaceDensity

/-! Identification by two independently computed ball limits. The
hypothesis here is a local ball limit for variational perimeter. -/
open Set Filter Metric MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace Crossing.Contact
open LiMath.Measure.FlatHausdorff
variable {n : ℕ} {E : Set (Model.X n)}

theorem raw_ac_reducedSurface (E : Set (Model.X n)) :
    rawReducedMeasure E ≪ reducedSurface E := by
  intro T hT
  rw [reducedSurface,Measure.smul_apply,smul_eq_mul] at hT
  exact (mul_eq_zero.mp hT).resolve_left (ENNReal.ofReal_pos.mpr (factor_pos _)).ne'

theorem reduced_surface_of_ball_limit (hn : 1 ≤ n) (he : Model.finitePerimeter E)
    (hv : volume E ≠ ⊤)
    (hlim : ∀ x ∈ reducedBoundary E, Tendsto
      (fun r : ℝ => (perimeterMeasure E).real (closedBall x r) / r^(n-1))
      (𝓝[>] 0) (𝓝 (volume.real (closedBall (0 : Model.X (n-1)) 1)))) :
    (indicatorGradient E).variation = reducedSurface E := by
  let W := volume.real (closedBall (0 : Model.X (n-1)) 1)
  have hw : 0 < W := ENNReal.toReal_pos
    ((measure_ball_pos volume (0 : Model.X (n-1)) one_pos).trans_le
      (measure_mono ball_subset_closedBall)).ne'
    (isCompact_closedBall _ _).measure_lt_top.ne
  apply (reduced_equality_iff_density hn he hv _).mpr
  obtain ⟨_,_,hD⟩ := reduced_density_characterization hn he hv
  have hR : ∀ᵐ x ∂rawReducedMeasure E, x ∈ reducedBoundary E :=
    ae_restrict_mem ((isPerimeterNormal_outerNormal hn he hv).borel he)
  filter_upwards [hR,hD,(raw_ac_reducedSurface E).ae_le
    (reduced_surface_density hn he hv)] with x hx hd hs
  apply (ENNReal.toReal_eq_toReal_iff' hd.2.1.ne ENNReal.ofReal_ne_top).mp
  have hf := factor_pos (n-1)
  rw [ENNReal.toReal_ofReal hf.le]
  have ht := ((hlim x hx).div hs hw.ne').mul_const (factor (n-1))
  rw [div_self hw.ne',one_mul] at ht
  apply tendsto_nhds_unique ((ENNReal.tendsto_toReal hd.2.1.ne).comp hd.2.2)
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  change 0 < r at hr
  simp only [Pi.div_apply]
  rw [div_div_div_cancel_right₀ (pow_ne_zero (n-1) hr.ne')]
  simp only [Function.comp_apply, Measure.real, reducedSurface,Measure.smul_apply,
    smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hf.le,
    ENNReal.toReal_div, indicatorGradient_variation hn he hv]
  rw [mul_comm (factor (n-1)),← div_div,div_mul_cancel₀ _ hf.ne']

end Crossing.Contact
end
