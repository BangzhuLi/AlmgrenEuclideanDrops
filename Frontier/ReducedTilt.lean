import LiMath.Measure.UnitTilt
import Frontier.ReducedGrowth

/-! The exterior normal on the variational reduced boundary has vanishing
integrated tilt at the surface scale, for every positive dilation. -/

open Set MeasureTheory Filter Metric Asymptotics
open scoped Topology ENNReal
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {E : Set (Model.X n)} {x : Model.X n}

/-- Every reduced point, not just almost every one. The threshold for r
may depend on the set, the point, the dilation and the tolerance. -/
theorem reduced_tilt_mul_le (hn : 1 ≤ n) (he : Model.finitePerimeter E)
    (hv : volume E ≠ ⊤) (hx : x ∈ reducedBoundary E) {a ε : ℝ} (ha : 0 < a) (hε : 0 < ε) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), (∫ y in closedBall x (a*r),
      ‖outerNormal E y - outerNormal E x‖ ∂perimeterMeasure E) ≤ ε * r ^ (n-1) := by
  have hN := isPerimeterNormal_outerNormal hn he hv
  let : IsFiniteMeasure (perimeterMeasure E) := ⟨hN.localMass.total.trans_lt he.2⟩
  have hi : Integrable (outerNormal E) (perimeterMeasure E) :=
    (integrable_const (μ := perimeterMeasure E) (1:ℝ)).mono'
      hN.measurable.aestronglyMeasurable (hN.unit.mono fun _ hy => hy.le)
  obtain ⟨hu,hl⟩ := hN.precise he hx
  obtain ⟨C,hC,hg⟩ := reduced_uniform_growth hn
  have hb : 0 < C * a ^ (n-1) := mul_pos hC (pow_pos ha _)
  have hm := LiMath.Measure.unit_tilt_eventually_le (S := fun r => closedBall x r)
    hi hN.unit hu hl (div_pos hε hb)
  obtain ⟨δ,hδ,hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hm.and (hg he hN x hx))
  refine mem_nhdsGT_iff_exists_Ioo_subset.mpr ⟨δ / a,div_pos hδ ha,?_⟩
  intro r hr
  obtain ⟨ht,hball⟩ := hs (show a*r ∈ Ioo 0 δ from
    ⟨mul_pos ha hr.1,(mul_comm a r).trans_lt ((lt_div_iff₀ ha).mp hr.2)⟩)
  refine ht.trans ((mul_le_mul_of_nonneg_left hball (div_pos hε hb).le).trans_eq ?_)
  rw [mul_pow,← mul_assoc C,← mul_assoc,div_mul_cancel₀ _ hb.ne']

theorem reduced_tilt_six_le (hn : 1 ≤ n) (he : Model.finitePerimeter E)
    (hv : volume E ≠ ⊤) (hx : x ∈ reducedBoundary E) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), (∫ y in closedBall x (6*r),
      ‖outerNormal E y - outerNormal E x‖ ∂perimeterMeasure E) ≤ ε * r ^ (n-1) :=
  reduced_tilt_mul_le hn he hv hx (by norm_num) hε

theorem reduced_tilt_mul_isLittleO (hn : 1 ≤ n) (he : Model.finitePerimeter E)
    (hv : volume E ≠ ⊤) (hx : x ∈ reducedBoundary E) {a : ℝ} (ha : 0 < a) :
    (fun r => ∫ y in closedBall x (a*r), ‖outerNormal E y - outerNormal E x‖
      ∂perimeterMeasure E) =o[𝓝[>] (0:ℝ)] (fun r => r ^ (n-1)) := by
  rw [isLittleO_iff]
  intro ε hε
  filter_upwards [reduced_tilt_mul_le hn he hv hx ha hε] with r hr
  rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
  rw [Real.norm_eq_abs]
  exact hr.trans (mul_le_mul_of_nonneg_left (le_abs_self _) hε.le)

end Crossing.Contact
end
