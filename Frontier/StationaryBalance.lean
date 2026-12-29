module

public import Frontier.TranslationBound
public import Frontier.StationaryBregman
public import Frontier.PerimeterTranslation

@[expose] public section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K E : Set (Model.X n)} {g : Model.X n → ℝ} {a m : ℝ} {π : Measure (Model.X n × Model.X n)}

theorem volume_translated (hk : MeasurableSet K) (u : Model.X n) :
    volume ((fun x => x + u) '' K) = volume K := by
  have hu : Measurable (fun x => x + u) := measurable_id.add_const u
  rw [← Measure.restrict_apply_univ, ← volume_restrict_translation hk u,
    Measure.map_apply hu MeasurableSet.univ, preimage_univ, Measure.restrict_apply_univ]

private theorem stationary_direction_nonneg (hn : 1 ≤ n) (hg : ContDiff ℝ 2 g)
    (hc : ConvexOn ℝ univ g) (h : StationaryGeometry g K a) (u : Model.X n) :
    0 ≤ ∫ x in K, inner ℝ (gradient g x) u := by
  have hk := h.1.1
  have hE : IsCompact ((fun x => x + u) '' K) := hk.image (continuous_id.add continuous_const)
  have hp : Model.finitePerimeter ((fun x => x + u) '' K) :=
    ⟨hE.measurableSet, by rw [perimeter_translation]; exact (geometric_finite_perimeter h).2⟩
  obtain ⟨π,hπ,hl,hcmp⟩ := comparison_from_stationary_geometry hn hg
    (hc.subset (subset_univ K) h.1.2.1) h hE.isBounded hp (volume_translated hk.measurableSet u)
  rw [perimeter_translation, sub_self, zero_add] at hcmp
  exact hcmp.trans (linearCost_shift_le hc hπ hl
    (hg.continuous.continuousOn.integrableOn_compact hk) u
    (((smooth_gradient_C1 hg).continuous.inner continuous_const).continuousOn.integrableOn_compact hk)
    (volume_restrict_translation hk.measurableSet u))

/-- Opposite translations in the comparison theorem give force balance
directly, without differentiating an integral over moving sets. -/
theorem stationary_direction_zero (hn : 1 ≤ n) (hg : ContDiff ℝ 2 g)
    (hc : ConvexOn ℝ univ g) (h : StationaryGeometry g K a) (u : Model.X n) :
    (∫ x in K, inner ℝ (gradient g x) u) = 0 := by
  have hh := stationary_direction_nonneg hn hg hc h (-u)
  simp only [inner_neg_right, integral_neg, neg_nonneg] at hh
  exact le_antisymm hh (stationary_direction_nonneg hn hg hc h u)

/-- Averaging the supporting planes using force balance proves a global
lower bound, even though T2 makes no coercivity assumption. -/
theorem stationary_bddBelow (hn : 1 ≤ n) (hg : ContDiff ℝ 2 g)
    (hc : ConvexOn ℝ univ g) (h : StationaryGeometry g K a) : BddBelow (range g) := by
  have hk := h.1.1
  have hv : 0 < (volume K).toReal :=
    ENNReal.toReal_pos (lt_of_lt_of_le (isOpen_interior.measure_pos volume h.1.2.2) (measure_mono interior_subset)).ne' hk.measure_lt_top.ne
  let q := fun x => g x - inner ℝ (gradient g x) x
  have hq : Continuous q := hg.continuous.sub ((smooth_gradient_C1 hg).continuous.inner continuous_id)
  refine ⟨(∫ x in K, q x) / (volume K).toReal, ?_⟩
  rintro _ ⟨y,rfl⟩
  have hi : IntegrableOn (fun x => inner ℝ (gradient g x) y) K :=
    ((smooth_gradient_C1 hg).continuous.inner continuous_const).continuousOn.integrableOn_compact hk
  have hq' : IntegrableOn q K := hq.continuousOn.integrableOn_compact hk
  have ha : (∫ x in K, q x + inner ℝ (gradient g x) y) ≤ ∫ _x in K, g y := by
    apply integral_mono (hq'.add hi) (integrableOn_const hk.measure_lt_top.ne)
    intro x
    change g x - inner ℝ (gradient g x) x + inner ℝ (gradient g x) y ≤ g y
    have ht := smooth_gradient_support hg hc x y
    rw [inner_sub_right] at ht
    linarith only [ht]
  rw [integral_add hq' hi, stationary_direction_zero hn hg hc h y, add_zero,
    setIntegral_const, smul_eq_mul, Measure.real, mul_comm] at ha
  exact (div_le_iff₀ hv).mpr ha

end Crossing.Contact
end
