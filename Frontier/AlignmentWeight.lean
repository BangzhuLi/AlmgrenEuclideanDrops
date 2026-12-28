import Frontier.AlignmentShift
import Frontier.DistanceGradient
import Frontier.PerimeterTranslation

/-! Change of alignment for weighted volume and arbitrary finite boundary
measures in Paper I 11.1. All shifts act on the same unshifted target. -/
open Set Filter MeasureTheory Metric
open scoped Topology ENNReal
noncomputable section
namespace Crossing.Contact.Alignment
variable {n : ℕ} {K E : Set (Model.X n)} {μ : Measure (Model.X n)}
    {p : Model.X n} {r : ℝ}

def weight (K : Set (Model.X n)) (u y : Model.X n) : ℝ :=
  min 1 |signedSupport K (y-u)|

def boundary (K : Set (Model.X n)) (μ : Measure (Model.X n)) (u : Model.X n) : ℝ :=
  ∫ y, weight K u y ^ 2 ∂μ

def layer (K E : Set (Model.X n)) (u : Model.X n) : ℝ :=
  ∫ y in symmDiff E (shift K u), weight K u y

theorem weight_nonneg (K : Set (Model.X n)) (u y : Model.X n) : 0 ≤ weight K u y :=
  le_min zero_le_one (abs_nonneg _)

theorem weight_continuous (hn : 1 ≤ n) (hk : Model.body K) (u : Model.X n) :
    Continuous (weight K u) :=
  continuous_const.min (((continuous_signedSupport hn hk).comp
    (continuous_id.sub continuous_const)).abs)

theorem weight_integrable [IsFiniteMeasure μ] (hn : 1 ≤ n) (hk : Model.body K)
    (u : Model.X n) : Integrable (weight K u) μ := by
  apply (integrable_const (1 : ℝ)).mono' (weight_continuous hn hk u).aestronglyMeasurable
  exact Eventually.of_forall fun y => by
    rw [Real.norm_of_nonneg (weight_nonneg K u y)]
    exact min_le_left _ _

theorem weight_sq_integrable [IsFiniteMeasure μ] (hn : 1 ≤ n) (hk : Model.body K)
    (u : Model.X n) : Integrable (fun y => weight K u y ^ 2) μ := by
  apply (integrable_const (1 : ℝ)).mono'
    ((weight_continuous hn hk u).pow 2).aestronglyMeasurable
  exact Eventually.of_forall fun y => by
    change ‖weight K u y ^ 2‖ ≤ 1
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    simpa using pow_le_pow_left₀ (weight_nonneg K u y)
      (show weight K u y ≤ 1 from min_le_left _ _) 2

private theorem signed_change (hn : 1 ≤ n) (hk : Model.body K) (u t y : Model.X n) :
    |signedSupport K (y-u) - signedSupport K (y-t)| ≤ ‖u-t‖ := by
  have h := (signedSupport_lipschitz hn hk).norm_sub_le (y-u) (y-t)
  simpa only [Real.norm_eq_abs,NNReal.coe_one,one_mul,sub_sub_sub_cancel_left,
    norm_sub_rev t u] using h

theorem weight_le (hn : 1 ≤ n) (hk : Model.body K) (u t y : Model.X n) :
    weight K u y ≤ weight K t y + gap u t := by
  have hu : weight K u y ≤ 1 := min_le_left _ _
  unfold gap
  rw [min_def]
  split
  · exact hu.trans (le_add_of_nonneg_left (weight_nonneg K t y))
  by_cases h : 1 ≤ |signedSupport K (y-t)|
  · unfold weight
    rw [min_eq_left h]
    exact hu.trans (le_add_of_nonneg_right (norm_nonneg _))
  unfold weight
  rw [min_eq_right (le_of_not_ge h)]
  exact (min_le_right _ _).trans (by
    linarith only [(abs_sub_abs_le_abs_sub (signedSupport K (y-u))
      (signedSupport K (y-t))).trans (signed_change hn hk u t y)])

theorem weight_le_gap (hn : 1 ≤ n) (hk : Model.body K) (u t : Model.X n)
    {y : Model.X n} (hy : y ∈ symmDiff (shift K t) (shift K u)) :
    weight K u y ≤ gap u t := by
  refine min_le_min le_rfl ?_
  have h := abs_le.mp (signed_change hn hk u t y)
  have hu : y ∈ shift K u ↔ signedSupport K (y-u) ≤ 0 :=
    (signedSupport_nonpos_iff hn hk).symm
  have ht : y ∈ shift K t ↔ signedSupport K (y-t) ≤ 0 :=
    (signedSupport_nonpos_iff hn hk).symm
  rcases hy with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · rw [abs_of_pos (lt_of_not_ge (mt hu.mpr h₂))]
    linarith only [h.2, ht.mp h₁]
  · rw [abs_of_nonpos (hu.mp h₁)]
    linarith only [h.1, lt_of_not_ge (mt ht.mpr h₂)]

theorem boundary_le [IsFiniteMeasure μ] (hn : 1 ≤ n) (hk : Model.body K)
    (u t : Model.X n) :
    boundary K μ u ≤ 2 * (boundary K μ t + μ.real univ * gap u t ^ 2) := by
  have hi := weight_sq_integrable (μ := μ) hn hk t
  have hj : Integrable (fun _ => gap u t ^ 2) μ := integrable_const _
  have h := integral_mono (weight_sq_integrable (μ := μ) hn hk u)
    ((hi.add hj).const_mul (2 : ℝ)) (by
      intro y
      change weight K u y ^ 2 ≤ 2 * (weight K t y ^ 2 + gap u t ^ 2)
      nlinarith only [pow_le_pow_left₀ (weight_nonneg K u y) (weight_le hn hk u t y) 2,
        sq_nonneg (weight K t y - gap u t)])
  simpa only [boundary,Pi.add_apply,integral_const_mul,integral_add hi hj,
    integral_const,smul_eq_mul] using h

private theorem finite_difference {U V : Set (Model.X n)}
    (hU : volume U ≠ ⊤) (hV : volume V ≠ ⊤) : volume (symmDiff U V) ≠ ⊤ :=
  ne_top_of_le_ne_top (measure_union_lt_top (lt_top_iff_ne_top.mpr hU)
    (lt_top_iff_ne_top.mpr hV)).ne (measure_mono symmDiff_subset_union)

theorem layer_le (hn : 1 ≤ n) (hk : Model.body K) (hr : 0 < r)
    (hb : closedBall p r ⊆ K) (he : MeasurableSet E) (hef : volume E ≠ ⊤)
    (u t : Model.X n) :
    layer K E u ≤ layer K E t + mass K E t * gap u t +
      factor n (volume.real K) r * gap u t ^ 2 := by
  let D := fun z => symmDiff E (shift K z)
  let L := symmDiff (shift K t) (shift K u)
  have hm := shift_measurable hk.1.measurableSet
  have hf (z) := (shift_volume hk.1.measurableSet z).trans_ne hk.1.measure_ne_top
  have hd (z) : MeasurableSet (D z) := he.symmDiff (hm z)
  have hl : MeasurableSet L := (hm t).symmDiff (hm u)
  have hdf (z) : volume (D z) ≠ ⊤ := finite_difference hef (hf z)
  have hlf : volume L ≠ ⊤ := finite_difference (hf t) (hf u)
  have hi (z) : IntegrableOn (weight K z) (D z) volume := by
    let _ : IsFiniteMeasure (volume.restrict (D z)) := isFiniteMeasure_restrict.mpr (hdf z)
    exact weight_integrable hn hk z
  let c := fun _ : Model.X n => gap u t
  have hj : IntegrableOn c (D t) volume := integrableOn_const (hdf t)
  have hk' : IntegrableOn c L volume := integrableOn_const hlf
  have hA := (integrable_indicator_iff (hd u)).mpr (hi u)
  have hB := (integrable_indicator_iff (hd t)).mpr (Integrable.add (hi t) hj)
  have hC := (integrable_indicator_iff hl).mpr hk'
  have hs : ∀ y, y ∈ D u → y ∈ D t ∨ y ∈ L := by
    unfold D L
    intro y
    simp only [Set.mem_symmDiff]
    tauto
  have hle : (D u).indicator (weight K u) ≤
      (D t).indicator (weight K t + c) + L.indicator c := by
    intro y
    rw [Pi.add_apply]
    have h₁ : 0 ≤ (D t).indicator (weight K t + c) y :=
      indicator_nonneg (fun z _ => add_nonneg (weight_nonneg _ _ z) (gap_nonneg u t)) _
    have h₂ : 0 ≤ L.indicator c y := indicator_nonneg (fun _ _ => gap_nonneg u t) _
    by_cases hy : y ∈ D u
    · rw [indicator_of_mem hy]
      rcases hs y hy with ht | hl'
      · refine le_add_of_le_of_nonneg ?_ h₂
        rw [indicator_of_mem ht]
        exact weight_le hn hk u t y
      · refine le_add_of_nonneg_of_le h₁ ?_
        rw [indicator_of_mem hl']
        exact weight_le_gap hn hk u t hl'
    · rw [indicator_of_notMem hy]
      exact add_nonneg h₁ h₂
  have h := integral_mono hA (hB.add hC) hle
  rw [integral_add' hB hC, integral_indicator (hd u), integral_indicator (hd t),
    integral_indicator hl, integral_add' (hi t) hj] at h
  unfold c at h
  rw [setIntegral_const,setIntegral_const,smul_eq_mul,smul_eq_mul] at h
  refine h.trans (add_le_add le_rfl ?_)
  rw [pow_two, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (reference_mass hk hr hb u t) (gap_nonneg u t)

/-- The source-centered symmetric difference is the translate of the
unshifted one. The translation is exactly the minimizing shift with sign reversed. -/
theorem recenter (K E : Set (Model.X n)) (u : Model.X n) :
    (fun y => y + (-u)) '' (symmDiff E (shift K u)) =
      symmDiff ((fun y => y-u) '' E) K := by
  rw [image_symmDiff (add_left_injective _)]
  have h : (fun y => y + (-u)) '' shift K u = K := by
    simpa only [shift,sub_eq_add_neg] using image_preimage_eq K (add_right_surjective (-u))
  rw [h]
  simp only [sub_eq_add_neg]

theorem mass_eq (hk : MeasurableSet K) (he : MeasurableSet E) (u : Model.X n) :
    mass K E u = volume.real (symmDiff ((fun y => y-u) '' E) K) := by
  unfold mass
  rw [← recenter]
  exact congrArg ENNReal.toReal (volume_translated (he.symmDiff (shift_measurable hk u)) (-u)).symm

theorem layer_eq (hn : 1 ≤ n) (hk : Model.body K) (he : MeasurableSet E) (u : Model.X n) :
    layer K E u = ∫ y in symmDiff ((fun y => y-u) '' E) K, min 1 (infDist y (frontier K)) := by
  rw [← recenter, ← volume_restrict_translation
    (he.symmDiff (shift_measurable hk.1.measurableSet u))]
  have hc : Continuous (fun y => min 1 (infDist y (frontier K))) :=
    continuous_const.min (continuous_infDist_pt _)
  rw [integral_map (show Measurable (fun y => y + (-u)) from measurable_id.add_const _).aemeasurable hc.aestronglyMeasurable]
  simp only [layer,weight,signedSupport_abs hn hk,sub_eq_add_neg]

theorem boundary_eq (hn : 1 ≤ n) (hk : Model.body K) (u : Model.X n) :
    boundary K μ u =
      ∫ y, (min 1 (infDist y (frontier K))) ^ 2 ∂μ.map (fun y => y-u) := by
  have hc : Continuous (fun y => (min 1 (infDist y (frontier K))) ^ 2) :=
    (continuous_const.min (continuous_infDist_pt _)).pow 2
  rw [integral_map (show Measurable (fun y => y - u) from measurable_id.sub measurable_const).aemeasurable hc.aestronglyMeasurable]
  simp only [boundary,weight,signedSupport_abs hn hk]

end Crossing.Contact.Alignment
