import Frontier.AlignmentWeight

/-! Paper I 11.1. A fixed-translation quadratic bound using only the
first layer moment. Unlike the infimum in ExteriorLayer the translation
here is retained, as required by a simultaneous alignment. -/
open Set Filter MeasureTheory Metric
open scoped Topology ENNReal
noncomputable section
namespace Crossing.Contact.Alignment
variable {n : ℕ} {K E : Set (Model.X n)} {p : Model.X n} {r : ℝ}

/-- Equal volumes remove the symmetric-difference estimate from the
input of the common-alignment transfer. The constant is uniform under
a common inradius bound and a common upper bound on volume. -/
theorem mass_sq_le_layer (hn : 1 ≤ n) (hk : Model.body K)
    (hr : 0 < r) (hr' : r ≤ 1) (hb : closedBall p r ⊆ K)
    (he : MeasurableSet E) (hv : volume E = volume K) (u : Model.X n) :
    r * mass K E u ^ 2 ≤ 24 * n * volume.real K * layer K E u := by
  let T := shift K u
  let D := E \ T
  let V := volume.real K
  let m := volume.real D
  have hnf : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hn' : 0 < (n : ℝ) := by linarith
  have hf := hv.trans_ne hk.1.measure_ne_top
  have ht : MeasurableSet T := shift_measurable hk.1.measurableSet u
  have htf := (shift_volume hk.1.measurableSet u).trans_ne hk.1.measure_ne_top
  have heq : mass K E u = 2*m := by
    unfold mass
    rw [measureReal_symmDiff_eq he ht hf htf]
    have h₁ := measureReal_inter_add_sdiff ht hf
    have h₂ := measureReal_inter_add_sdiff he htf
    rw [inter_comm,show volume.real (shift K u) = volume.real E from
      congrArg ENNReal.toReal ((shift_volume hk.1.measurableSet u).trans hv.symm)] at h₂
    change _ = 2 * volume.real (E \ T)
    linarith only [h₁,h₂]
  rw [heq]
  have hm : m ≤ V := (measureReal_mono sdiff_subset hf).trans_eq (congrArg ENNReal.toReal hv)
  rcases (show 0 ≤ m from measureReal_nonneg).eq_or_lt with h0|hm0
  · rw [← h0,mul_zero,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero]
    exact mul_nonneg (mul_nonneg (by positivity) measureReal_nonneg)
      (integral_nonneg (weight_nonneg K u))
  have hV := hm0.trans_le hm
  let s := m / (3 * n * V)
  have hs0 : 0 < s := by unfold s; positivity
  have hs : s ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨hs0,(div_lt_iff₀ (by positivity : 0 < 3 * (n:ℝ) * V)).mpr ?_⟩
    nlinarith
  have hns : (n:ℝ)*s ≤ 1/3 := by
    unfold s
    rw [← mul_div_assoc,div_le_iff₀ (by positivity : 0 < 3 * (n:ℝ) * V)]
    nlinarith
  have hid : 3 * (n:ℝ) * s * V = m := by unfold s; field_simp
  let B := {y | signedSupport K (y-u) ≤ s*r}
  have hB : MeasurableSet B := measurableSet_le
    ((continuous_signedSupport hn hk).comp (continuous_id.sub continuous_const)).measurable
    measurable_const
  have hD : MeasurableSet D := he.diff ht
  have hd : volume D ≠ ⊤ := ne_top_of_le_ne_top hf (measure_mono sdiff_subset)
  have hsmall : 2 * volume.real (D ∩ B) ≤ m := by
    have hj : (fun y => y+u) ⁻¹' (D ∩ B) ⊆ {z | signedSupport K z ≤ s*r} \ K := by
      intro z hz
      have hz' : z+u ∈ D ∩ B := hz
      simpa only [B,T,shift,Set.mem_ofPred_eq,Set.mem_preimage,add_sub_cancel_right,
        Set.mem_sdiff] using And.intro hz'.2 hz'.1.2
    have hl := signed_layer_mass hn hk hr hb hs hns hj
    rw [Measure.real,(measurePreserving_add_right volume u).measure_preimage
      (hD.inter hB).nullMeasurableSet] at hl
    exact hl.trans_eq hid
  have hlarge : m ≤ 2 * volume.real (D \ B) := by
    have hi : volume.real (D ∩ B) + volume.real (D \ B) = m := measureReal_inter_add_sdiff hB hd
    linarith only [hi,hsmall]
  have hsub : D \ B ⊆ symmDiff E T := fun _ hx => Or.inl hx.1
  have hit : IntegrableOn (weight K u) (symmDiff E T) volume := by
    have hfin : volume (symmDiff E T) ≠ ⊤ :=
      ne_top_of_le_ne_top (measure_union_lt_top (lt_top_iff_ne_top.mpr hf)
        (lt_top_iff_ne_top.mpr htf)).ne (measure_mono symmDiff_subset_union)
    let _ : IsFiniteMeasure (volume.restrict (symmDiff E T)) :=
      isFiniteMeasure_restrict.mpr hfin
    exact weight_integrable hn hk u
  have hl : volume.real (D \ B) * (s*r) ≤ layer K E u := by
    have hlow : ∀ y ∈ D \ B, s*r ≤ weight K u y := by
      intro y hy
      have hgt : ¬ signedSupport K (y-u) ≤ s*r := hy.2
      exact le_min ((mul_le_mul_of_nonneg_right hs.2.le hr.le).trans (by simpa using hr'))
        ((lt_of_not_ge hgt).le.trans (le_abs_self _))
    have hw := setIntegral_mono_on (integrableOn_const (C := s*r)
      (ne_top_of_le_ne_top hd (measure_mono sdiff_subset))) (hit.mono_set hsub) (hD.diff hB) hlow
    rw [setIntegral_const,smul_eq_mul] at hw
    exact hw.trans (setIntegral_mono_set hit (Eventually.of_forall (weight_nonneg K u))
      (Eventually.of_forall hsub))
  have hw : m * (s*r) ≤ 2 * layer K E u := by
    linarith only [mul_le_mul_of_nonneg_right hlarge (mul_pos hs0 hr).le,hl]
  calc
    _ = 12 * (n:ℝ) * V * (m * (s*r)) := by
      calc
        _ = 4 * r * m * (3 * n * s * V) := by rw [hid]; ring
        _ = _ := by ring
    _ ≤ 12 * (n:ℝ) * V * (2 * layer K E u) :=
      mul_le_mul_of_nonneg_left hw (by positivity)
    _ = _ := by unfold V; ring

end Crossing.Contact.Alignment
