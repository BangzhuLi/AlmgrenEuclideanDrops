module

public import Frontier.HalfChord

@[expose] public section

/-! Integrating a half-chord estimate over a bounded convex set.
The moving endpoint has coefficient at least one half. -/
open Set Filter MeasureTheory MeasureTheory.Measure Metric
open scoped Topology ENNReal ContDiff Pointwise
noncomputable section
namespace Crossing.Contact

variable {n : ℕ} {V : Set (Model.X n)} {Z : Model.X n → Model.X n} {B R : ℝ}

theorem halfChord_mem (hv : Convex ℝ V)
    {x y} (hx : x ∈ V) (hy : y ∈ V) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    halfChord x y t ∈ V := by
  exact hv hx hy (by linarith [ht.2] : 0 ≤ 1-t/2)
    (by linarith [ht.1] : 0 ≤ t/2) (by ring)

private theorem halfChord_slice
    (hm : MeasurableSet V) (hb : Bornology.IsBounded V) (hv : Convex ℝ V)
    {e : Model.X n → ℝ} (he : Continuous e) (hp : ∀ x, 0 ≤ e x)
    {y} (hy : y ∈ V) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    (∫ x in V, e (halfChord x y t)) ≤ 2^n * ∫ x in V, e x := by
  let r := 1-t/2
  let u := (t/2) • y
  let g := fun z => V.indicator e (z+u)
  have hr : 1/2 ≤ r := by unfold r; linarith [ht.2]
  have hr' : 0 < r := by linarith
  have h0 : IntegrableOn e V volume :=
    (he.continuousOn.integrableOn_compact hb.isCompact_closure).mono_set subset_closure
  have hi : Integrable (V.indicator e) volume := (integrable_indicator_iff hm).mpr h0
  have hg : Integrable g volume := by
    have ha := measurePreserving_add_right volume u
    have h : Integrable (V.indicator e) (volume.map (fun z => z+u)) := by
      rw [ha.map_eq]
      exact hi
    exact (integrable_map_measure h.1 ha.measurable.aemeasurable).mp h
  have hg' : 0 ≤ᵐ[volume] g := Eventually.of_forall
    fun _ => indicator_nonneg (fun z _ => hp z) _
  have hge : (∫ z, g z) = ∫ z in V, e z := by
    rw [← integral_indicator hm]
    exact (measurePreserving_add_right volume u).integral_comp
      (MeasurableEquiv.addRight u).measurableEmbedding (V.indicator e)
  have hle : (r ^ Module.finrank ℝ (Model.X n))⁻¹ ≤ (2:ℝ)^n := by
    have hr2 : r⁻¹ ≤ 2 := (inv_le_iff_one_le_mul₀ hr').mpr (by linarith)
    rw [← inv_pow]
    simpa [Model.X] using pow_le_pow_left₀ (inv_nonneg.mpr hr'.le) hr2 n
  calc
    _ = ∫ x in V, g (r • x) := by
      apply setIntegral_congr_fun hm
      intro x hx
      symm
      exact indicator_of_mem (halfChord_mem hv hx hy ht) e
    _ = (r ^ Module.finrank ℝ (Model.X n))⁻¹ * ∫ z in r • V, g z := by
      rw [Measure.setIntegral_comp_smul_of_pos volume g V hr',smul_eq_mul]
    _ ≤ (2:ℝ)^n * ∫ z, g z :=
      mul_le_mul hle (setIntegral_le_integral hg hg')
        (integral_nonneg_of_ae (ae_restrict_of_ae hg')) (by positivity)
    _ = _ := by rw [hge]

private theorem halfChord_prod_integrable
    (hb : Bornology.IsBounded V) {e : Model.X n → ℝ} (he : Continuous e) (y : Model.X n) :
    Integrable (fun p : Model.X n × ℝ => e (halfChord p.1 y p.2))
      ((volume.restrict V).prod (volume.restrict (Icc (0:ℝ) 1))) := by
  let I := Icc (0:ℝ) 1
  let G := fun p : Model.X n × ℝ => e (halfChord p.1 y p.2)
  have hc : Continuous G := by unfold G halfChord; fun_prop
  have hi : Integrable G ((volume.restrict V).prod (volume.restrict I)) := by
    rw [Measure.prod_restrict]
    exact (hc.continuousOn.integrableOn_compact
      (hb.isCompact_closure.prod (isCompact_Icc (a := (0:ℝ)) (b := 1)))).mono_set
        (prod_mono subset_closure Subset.rfl)
  exact hi

theorem halfChord_fubini
    (hm : MeasurableSet V) (hb : Bornology.IsBounded V) (hv : Convex ℝ V)
    {e : Model.X n → ℝ} (he : Continuous e) (hp : ∀ x, 0 ≤ e x)
    {y} (hy : y ∈ V) :
    (∫ x in V, ∫ t in Icc (0:ℝ) 1, e (halfChord x y t)) ≤ 2^n * ∫ x in V, e x := by
  let I := Icc (0:ℝ) 1
  let G := fun p : Model.X n × ℝ => e (halfChord p.1 y p.2)
  have hi : Integrable G ((volume.restrict V).prod (volume.restrict I)) :=
    halfChord_prod_integrable hb he y
  change (∫ x in V, ∫ t in I, G (x,t)) ≤ _
  rw [← integral_prod G hi,integral_prod_symm G hi]
  have hle := setIntegral_mono_on hi.integral_prod_right
    (show IntegrableOn (fun _ => (2:ℝ)^n * ∫ x in V, e x) I volume from
      continuousOn_const.integrableOn_Icc)
    measurableSet_Icc (fun t ht => halfChord_slice hm hb hv he hp hy ht)
  rw [setIntegral_const,smul_eq_mul] at hle
  have hI : volume.real I = 1 := by unfold I; rw [Real.volume_real_Icc]; norm_num
  rwa [hI,one_mul] at hle

theorem halfChord_integrated
    (hm : MeasurableSet V) (hb : Bornology.IsBounded V) (hv : Convex ℝ V)
    (hZ : ContDiff ℝ 1 Z) (hR : 0 ≤ R) (hB : 0 ≤ B)
    (hr : ∀ x ∈ V, ‖x‖ ≤ R) (hz : ∀ x ∈ V, ‖Z x‖ ≤ B)
    {y} (hy : y ∈ V) :
    (∫ x in V, ‖Z (halfChord x y 1)-Z x‖^2) ≤
      (R^2+4*B*R) * (2^n * ∫ x in V, mixedSlope Z x) := by
  have hc : Continuous (fun x => ‖Z (halfChord x y 1)-Z x‖^2) := by
    have h := hZ.continuous
    unfold halfChord
    fun_prop
  have hi : IntegrableOn (fun x => ‖Z (halfChord x y 1)-Z x‖^2) V volume :=
    (hc.continuousOn.integrableOn_compact hb.isCompact_closure).mono_set subset_closure
  have he := mixedSlope_continuous hZ
  have he' := (halfChord_prod_integrable hb he y).integral_prod_left
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (halfChord_fubini hm hb hv he (mixedSlope_nonneg Z) hy) (by positivity : 0 ≤ R^2+4*B*R))
  rw [← integral_const_mul]
  exact setIntegral_mono_on hi (he'.const_mul _) hm fun x hx =>
    halfChord_square_le hZ hR hB (hr x hx) (hr y hy) (hz x hx)
      (hz _ (halfChord_mem hv hx hy ⟨zero_le_one,le_rfl⟩))


end Crossing.Contact
end
