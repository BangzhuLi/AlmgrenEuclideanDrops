module

public import Frontier.SignedLayer

@[expose] public section

/-! A quadratic lower bound on a truncated first moment outside any translate. -/
open Set Filter MeasureTheory Metric
open scoped Topology NNReal ENNReal Pointwise RealInnerProductSpace
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K E : Set (Model.X n)} {p : Model.X n} {r : ℝ}

theorem translate_asymmetry_bound (hk : Model.body K) (he : MeasurableSet E)
    (hv : volume E = volume K) (u : Model.X n) :
    Model.asymmetry K E ≤ 2 * volume.real (E \ ((fun x => x + u) '' K)) := by
  have ht := (measurableEmbedding_addRight u).measurableSet_image' hk.1.measurableSet
  have h := (measurePreserving_add_right volume u).measure_preimage ht.nullMeasurableSet
  rw [preimage_image_eq _ (add_left_injective _)] at h
  have hf : volume K ≠ ⊤ := hk.1.measure_ne_top
  refine (asymmetry_le_shift K E u).trans ?_
  rw [measureReal_symmDiff_eq he ht (hv.trans_ne hf) (h.symm.trans_ne hf)]
  have h1 := measureReal_inter_add_sdiff ht (hv.trans_ne hf)
  have h2 := measureReal_inter_add_sdiff he (h.symm.trans_ne hf)
  rw [inter_comm] at h2
  rw [show volume.real E = volume.real K from congrArg ENNReal.toReal hv] at h1
  rw [show volume.real ((fun x => x + u) '' K) = volume.real K from congrArg ENNReal.toReal h.symm] at h2
  linarith

def outerHeight (K : Set (Model.X n)) (u y : Model.X n) : ℝ :=
  min 1 (max 0 (signedSupport K (y-u)))

theorem outerHeight_integrable (hn : 1 ≤ n) (hk : Model.body K) (he : volume E ≠ ⊤)
    (u : Model.X n) : IntegrableOn (outerHeight K u) E volume := by
  have hc : Continuous (outerHeight K u) :=
    continuous_const.min (continuous_const.max
      ((continuous_signedSupport hn hk).comp (continuous_id.sub continuous_const)))
  apply (integrableOn_const (C := (1:ℝ)) he).mono' hc.aestronglyMeasurable
  exact Eventually.of_forall fun x => by
    unfold outerHeight
    rw [Real.norm_of_nonneg (le_min zero_le_one (le_max_left _ _))]
    exact min_le_left _ _

theorem asymmetry_sq_le_outerHeight (hn : 1 ≤ n) (hk : Model.body K) (hr : 0 < r)
    (hr1 : r ≤ 1) (hb : closedBall p r ⊆ K) (he : MeasurableSet E)
    (hv : volume E = volume K) (u : Model.X n) :
    r * (Model.asymmetry K E)^2 ≤
      24 * n * volume.real K * ∫ y in E, outerHeight K u y := by
  let T := (fun x => x + u) '' K
  let D := E \ T
  let m := volume.real D
  let V := volume.real K
  have hnf : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hn' : 0 < (n:ℝ) := by linarith
  have hf := hv.trans_ne hk.1.measure_ne_top
  have hit := outerHeight_integrable hn hk hf u
  have hpos : ∀ y, 0 ≤ outerHeight K u y := fun _ => le_min zero_le_one (le_max_left _ _)
  have ha : Model.asymmetry K E ≤ 2*m := translate_asymmetry_bound hk he hv u
  have hα := asymmetry_nonneg K E
  have hm : m ≤ V := (measureReal_mono sdiff_subset hf).trans_eq (congrArg ENNReal.toReal hv)
  rcases (show 0 ≤ m from measureReal_nonneg).eq_or_lt with h0|hm0
  · rw [show Model.asymmetry K E = 0 by linarith, zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero]
    exact mul_nonneg (mul_nonneg (by positivity) measureReal_nonneg) (integral_nonneg hpos)
  have hV := hm0.trans_le hm
  let s := m / (3 * n * V)
  have hs0 : 0 < s := by unfold s;positivity
  have hs : s ∈ Ioo (0:ℝ) 1 := by
    refine ⟨hs0,(div_lt_iff₀ (by positivity : 0 < 3 * (n:ℝ) * V)).mpr ?_⟩
    nlinarith
  have hns : (n:ℝ)*s ≤ 1/3 := by
    unfold s
    rw [← mul_div_assoc,div_le_iff₀ (by positivity : 0 < 3 * (n:ℝ) * V)]
    nlinarith
  have hid : 3 * (n:ℝ) * s * V = m := by unfold s;field_simp
  let B := {y | signedSupport K (y-u) ≤ s*r}
  have hB : MeasurableSet B := measurableSet_le
    ((continuous_signedSupport hn hk).comp (continuous_id.sub continuous_const)).measurable measurable_const
  have hD : MeasurableSet D := he.diff ((measurableEmbedding_addRight u).measurableSet_image' hk.1.measurableSet)
  have hd : volume D ≠ ⊤ := ne_top_of_le_ne_top hf (measure_mono sdiff_subset)
  have hsmall : 2 * volume.real (D ∩ B) ≤ m := by
    have hj : (fun y => y+u) ⁻¹' (D ∩ B) ⊆ {z | signedSupport K z ≤ s*r} \ K := by
      intro z hz
      have hz' : z+u ∈ D ∩ B := hz
      refine ⟨?_,fun hzK => hz'.1.2 ⟨z,hzK,rfl⟩⟩
      simpa [B] using hz'.2
    have hl := signed_layer_mass hn hk hr hb hs hns hj
    rw [Measure.real,(measurePreserving_add_right volume u).measure_preimage
      (hD.inter hB).nullMeasurableSet] at hl
    exact hl.trans_eq hid
  have hlarge : m ≤ 2 * volume.real (D \ B) := by
    have hi : volume.real (D ∩ B) + volume.real (D \ B) = m := measureReal_inter_add_sdiff hB hd
    linarith only [hi,hsmall]
  have hsub : D \ B ⊆ E := sdiff_subset.trans sdiff_subset
  have hl : volume.real (D \ B) * (s*r) ≤ ∫ y in E, outerHeight K u y := by
    have hlow : ∀ y ∈ D \ B, s*r ≤ outerHeight K u y := by
      intro y hy
      have hgt : ¬ signedSupport K (y-u) ≤ s*r := hy.2
      exact le_min ((mul_le_mul_of_nonneg_right hs.2.le hr.le).trans (by simpa using hr1))
        ((lt_of_not_ge hgt).le.trans (le_max_right _ _))
    have hw := setIntegral_mono_on (integrableOn_const (C := s*r)
      (ne_top_of_le_ne_top hf (measure_mono hsub))) (hit.mono_set hsub) (hD.diff hB) hlow
    rw [setIntegral_const,smul_eq_mul] at hw
    exact hw.trans (setIntegral_mono_set hit (Eventually.of_forall hpos)
      (Eventually.of_forall fun _ hy => hsub hy))
  have hw : m * (s*r) ≤ 2 * ∫ y in E, outerHeight K u y := by
    linarith only [mul_le_mul_of_nonneg_right hlarge (mul_pos hs0 hr).le,hl]
  calc
    _ ≤ r * (2*m)^2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hα ha 2) hr.le
    _ = 12 * (n:ℝ) * V * (m * (s*r)) := by
      calc
        _ = 4 * r * m * (3 * n * s * V) := by rw [hid];ring
        _ = _ := by ring
    _ ≤ 12 * (n:ℝ) * V * (2 * ∫ y in E, outerHeight K u y) :=
      mul_le_mul_of_nonneg_left hw (by positivity)
    _ = _ := by unfold V;ring

end Crossing.Contact
end
