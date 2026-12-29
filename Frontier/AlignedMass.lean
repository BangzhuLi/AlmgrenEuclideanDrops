module

public import Frontier.AlignedCost

@[expose] public section

/-! A fixed-translation estimate for Paper I §10.1. A truncated quadratic
displacement controls the cube of the global symmetric difference. This
qualitative bridge does not supply the sharp square estimate. -/
open Set Filter MeasureTheory Metric
open scoped Topology ENNReal
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K S E : Set (Model.X n)} {Y : Model.X n → Model.X n}
  {a p : Model.X n} {r t : ℝ}

/-- Outside the thickness `t` collar the transported mass comes either
from the excess source or from displacements paying at least `t^2`. -/
theorem translated_far_mass_le (hn : 1 ≤ n) (hk : Model.body K)
    (hs : volume S ≠ ⊤) (hy : AEMeasurable Y (volume.restrict S))
    (hp : (volume.restrict S).map Y = volume.restrict E)
    (ht : t ∈ Ioc (0:ℝ) 1) (a : Model.X n) :
    volume.real (E \ {y | signedSupport K (y-a) ≤ t}) * t^2 ≤
      volume.real (S \ K) + ∫ x in S, min 1 (‖Y x - x - a‖^2) := by
  let B := {y | signedSupport K (y-a) ≤ t}
  let c := fun x => min 1 (‖Y x - x - a‖^2)
  have hb : MeasurableSet B := measurableSet_le
    ((continuous_signedSupport hn hk).comp (continuous_id.sub continuous_const)).measurable measurable_const
  have ht' : t^2 ≤ 1 := by nlinarith [ht.1, ht.2]
  have hc (x) : 0 ≤ c x := le_min zero_le_one (sq_nonneg _)
  have hi := trunc_displacement_integrable hs hy a
  have h1 := integrableOn_const (C := (1:ℝ)) hs
  have h2 := integrableOn_const (C := t^2) hs
  have hK := hk.1.measurableSet
  let F := Bᶜ.indicator (fun _ => t^2)
  have hm : Measurable F := measurable_const.indicator hb.compl
  have hf : IntegrableOn (fun x => F (Y x)) S volume := by
    apply h2.mono' (hm.comp_aemeasurable hy).aestronglyMeasurable
    apply Eventually.of_forall
    intro x
    by_cases h : Y x ∈ Bᶜ
    · simp [F,h,Real.norm_of_nonneg (sq_nonneg t)]
    · simp [F,h,sq_nonneg t]
  have he : (∫ x in S, F (Y x)) = volume.real (E \ B) * t^2 := by
    rw [← integral_map hy hm.aestronglyMeasurable,hp]
    unfold F
    rw [setIntegral_indicator hb.compl,setIntegral_const,smul_eq_mul]
    rfl
  have hh : (∫ x in S, Kᶜ.indicator (fun _ => (1:ℝ)) x) = volume.real (S \ K) := by
    rw [setIntegral_indicator hK.compl,setIntegral_const,smul_eq_mul,mul_one]
    rfl
  rw [← he,← hh,← integral_add (h1.indicator hK.compl) hi]
  apply integral_mono hf ((h1.indicator hK.compl).add hi)
  intro x
  change F (Y x) ≤ Kᶜ.indicator (fun _ => (1:ℝ)) x + c x
  by_cases hx : x ∈ Kᶜ
  · rw [indicator_of_mem hx]
    apply le_add_of_le_of_nonneg _ (hc x)
    by_cases hy' : Y x ∈ Bᶜ
    · exact (indicator_of_mem hy' _).trans_le ht'
    · exact (indicator_of_notMem hy' _).trans_le zero_le_one
  rw [indicator_of_notMem hx,zero_add]
  by_cases hy' : Y x ∈ Bᶜ
  · unfold F
    rw [indicator_of_mem hy']
    have hl : t < signedSupport K (Y x - a) := lt_of_not_ge hy'
    have hx' := (signedSupport_nonpos_iff hn hk).mpr (not_not.mp hx)
    have hh' := (signedSupport_lipschitz hn hk).norm_sub_le (Y x-a) x
    rw [Real.norm_eq_abs,NNReal.coe_one,one_mul,sub_right_comm (Y x) a x] at hh'
    have ht0 : t ≤ ‖Y x - x - a‖ := by linarith only [hx',hl,(abs_le.mp hh').2]
    exact le_min ht' (pow_le_pow_left₀ ht.1.le ht0 2)
  · exact (indicator_of_notMem hy' _).trans_le (hc x)

/-- A cubic bound at the prescribed translate; the source and reference
may differ. Neither injectivity nor a first-moment assumption is used. -/
theorem translated_symmDiff_cube_le (hn : 1 ≤ n) (hk : Model.body K)
    (hr : r ∈ Ioc (0:ℝ) 1) (hb : closedBall p r ⊆ K)
    (hs : volume S ≠ ⊤) (he : MeasurableSet E) (hv : volume E = volume K)
    (hy : AEMeasurable Y (volume.restrict S))
    (hp : (volume.restrict S).map Y = volume.restrict E) (a : Model.X n) :
    r^2 * (volume.real (symmDiff E ((fun x => x+a) '' K)))^3 ≤
      144 * (n:ℝ)^2 * (volume.real K)^2 *
        (volume.real (S \ K) + ∫ x in S, min 1 (‖Y x - x - a‖^2)) := by
  let T := (fun x => x+a) '' K
  let D := E \ T
  let V := volume.real K
  let m := volume.real D
  have hnf : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hn' : 0 < (n:ℝ) := by linarith
  have hf := hv.trans_ne hk.1.measure_ne_top
  have ht : MeasurableSet T := (measurableEmbedding_addRight a).measurableSet_image' hk.1.measurableSet
  have ht' : volume T = volume K := volume_translated hk.1.measurableSet a
  have hh : volume.real (symmDiff E T) = 2*m := by
    have hf' := ht'.trans_ne hk.1.measure_ne_top
    rw [measureReal_symmDiff_eq he ht hf hf']
    have h1 := measureReal_inter_add_sdiff ht hf
    have h2 := measureReal_inter_add_sdiff he hf'
    rw [inter_comm] at h2
    rw [show volume.real E = volume.real T from congrArg ENNReal.toReal (hv.trans ht'.symm)] at h1
    unfold m D
    linarith only [h1,h2]
  rw [hh]
  have hm : m ≤ V := (measureReal_mono sdiff_subset hf).trans_eq (congrArg ENNReal.toReal hv)
  rcases (show 0 ≤ m from measureReal_nonneg).eq_or_lt with h0|hm0
  · rw [← h0,mul_zero,zero_pow (by decide : (3:ℕ) ≠ 0),mul_zero]
    exact mul_nonneg (by positivity) (add_nonneg measureReal_nonneg
      (integral_nonneg fun _ => le_min zero_le_one (sq_nonneg _)))
  have hV := hm0.trans_le hm
  let s := m / (3 * n * V)
  have hs0 : 0 < s := by unfold s; positivity
  have hsr : s ∈ Ioo (0:ℝ) 1 := by
    refine ⟨hs0,(div_lt_iff₀ (by positivity : 0 < 3 * (n:ℝ) * V)).mpr ?_⟩
    nlinarith
  have hns : (n:ℝ)*s ≤ 1/3 := by
    unfold s
    rw [← mul_div_assoc,div_le_iff₀ (by positivity : 0 < 3 * (n:ℝ) * V)]
    nlinarith
  have hid : 3 * (n:ℝ) * s * V = m := by unfold s;field_simp
  let B := {y | signedSupport K (y-a) ≤ s*r}
  have hB : MeasurableSet B := measurableSet_le
    ((continuous_signedSupport hn hk).comp (continuous_id.sub continuous_const)).measurable measurable_const
  have hD : MeasurableSet D := he.diff ht
  have hd : volume D ≠ ⊤ := ne_top_of_le_ne_top hf (measure_mono sdiff_subset)
  have hsmall : 2 * volume.real (D ∩ B) ≤ m := by
    have hj : (fun y => y+a) ⁻¹' (D ∩ B) ⊆ {z | signedSupport K z ≤ s*r} \ K := by
      intro z hz
      have hz' : z+a ∈ D ∩ B := hz
      refine ⟨?_,fun hzK => hz'.1.2 ⟨z,hzK,rfl⟩⟩
      simpa [B] using hz'.2
    have hl := signed_layer_mass hn hk hr.1 hb hsr hns hj
    rw [Measure.real,(measurePreserving_add_right volume a).measure_preimage
      (hD.inter hB).nullMeasurableSet] at hl
    exact hl.trans_eq hid
  have hlarge : m ≤ 2 * volume.real (E \ B) := by
    have hi : volume.real (D ∩ B) + volume.real (D \ B) = m := measureReal_inter_add_sdiff hB hd
    have hl : volume.real (D \ B) ≤ volume.real (E \ B) :=
      measureReal_mono (sdiff_subset_sdiff_left sdiff_subset)
        (ne_top_of_le_ne_top hf (measure_mono sdiff_subset))
    linarith only [hi,hsmall,hl]
  have hsr' : s*r ∈ Ioc (0:ℝ) 1 := ⟨mul_pos hs0 hr.1,
    (mul_le_mul_of_nonneg_right hsr.2.le hr.1.le).trans (by simpa using hr.2)⟩
  have hfar := translated_far_mass_le hn hk hs hy hp hsr' a
  have hw : m * (s*r)^2 ≤ 2 * (volume.real (S \ K) + ∫ x in S, min 1 (‖Y x - x - a‖^2)) :=
    (mul_le_mul_of_nonneg_right hlarge (sq_nonneg (s*r))).trans (by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hfar zero_le_two)
  calc
    _ = 72 * (n:ℝ)^2 * V^2 * (m * (s*r)^2) := by
      calc
        _ = 8 * r^2 * m * (3 * (n:ℝ) * s * V)^2 := by rw [hid]; ring
        _ = _ := by ring
    _ ≤ 72 * (n:ℝ)^2 * V^2 * _ := mul_le_mul_of_nonneg_left hw (by positivity)
    _ = _ := by unfold V; ring

end Crossing.Contact
end