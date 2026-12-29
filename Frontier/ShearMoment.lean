module

public import Frontier.Model
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section

/-! A bounded kernel on differences tests shape up to translation.
All integrals use unnormalized volume. -/

open Set Filter MeasureTheory Metric
open scoped ENNReal Topology RealInnerProductSpace
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K E F : Set (Model.X n)}

/-- A translation-invariant statistic for uniform mass on any compact set. -/
def pairMoment (K : Set (Model.X n)) (f : Model.X n → ℝ) : ℝ :=
  ∫ x in K, ∫ y in K, f (x - y)

private theorem projectedMoment_continuous (hk : IsCompact K)
    {f : Model.X n → ℝ} (hf : Continuous f) :
    Continuous (fun x => ∫ y in K, f (x - y)) := by
  exact continuous_parametric_integral_of_continuous (f := fun x y => f (x - y))
    (hf.comp (continuous_fst.sub continuous_snd)) hk

private theorem integral_difference_le (he : IsCompact E) (hf : IsCompact F)
    {f : Model.X n → ℝ} (hc : Continuous f) {B : ℝ} (hb : ∀ x, ‖f x‖ ≤ B) :
    |(∫ x in E, f x) - ∫ x in F, f x| ≤ B * volume.real (symmDiff E F) := by
  have h1 : |(∫ x in E, f x) - ∫ x in E ∩ F, f x| ≤ B * volume.real (E \ F) := by
    rw [← setIntegral_sdiff (he.measurableSet.inter hf.measurableSet)
        (hc.continuousOn.integrableOn_compact he) inter_subset_left,
      show E \ (E ∩ F) = E \ F by ext x; simp, ← Real.norm_eq_abs]
    exact norm_setIntegral_le_of_norm_le_const
      (lt_of_le_of_lt (measure_mono sdiff_subset) he.measure_lt_top) fun x _ => hb x
  have h2 : |(∫ x in F, f x) - ∫ x in E ∩ F, f x| ≤ B * volume.real (F \ E) := by
    rw [← setIntegral_sdiff (he.measurableSet.inter hf.measurableSet)
        (hc.continuousOn.integrableOn_compact hf) inter_subset_right,
      show F \ (E ∩ F) = F \ E by ext x; simp, ← Real.norm_eq_abs]
    exact norm_setIntegral_le_of_norm_le_const
      (lt_of_le_of_lt (measure_mono sdiff_subset) hf.measure_lt_top) fun x _ => hb x
  rw [measureReal_symmDiff_eq he.measurableSet hf.measurableSet
      he.measure_lt_top.ne hf.measure_lt_top.ne, mul_add]
  exact (abs_sub_le _ (∫ x in E ∩ F, f x) _).trans
    (add_le_add h1 (by rw [abs_sub_comm]; exact h2))

/-- No position-dependent moment bound is needed for a bounded kernel. -/
theorem pairMoment_difference_le (he : IsCompact E) (hf : IsCompact F)
    {f : Model.X n → ℝ} (hc : Continuous f) {B : ℝ} (hb : ∀ x, ‖f x‖ ≤ B) :
    |pairMoment E f - pairMoment F f| ≤
      B * (volume.real E + volume.real F) * volume.real (symmDiff E F) := by
  let q := fun (S : Set (Model.X n)) (x : Model.X n) => ∫ y in S, f (x - y)
  have h1 : |(∫ x in E, q E x) - ∫ x in F, q E x| ≤
      B * volume.real E * volume.real (symmDiff E F) :=
    integral_difference_le he hf (projectedMoment_continuous he hc) fun x =>
      norm_setIntegral_le_of_norm_le_const he.measure_lt_top (fun y _ => hb (x - y))
  have h2 : |(∫ x in F, q E x) - ∫ x in F, q F x| ≤
      B * volume.real (symmDiff E F) * volume.real F := by
    have hcE : Continuous (q E) := projectedMoment_continuous he hc
    have hcF : Continuous (q F) := projectedMoment_continuous hf hc
    rw [← integral_sub (hcE.continuousOn.integrableOn_compact hf)
      (hcF.continuousOn.integrableOn_compact hf), ← Real.norm_eq_abs]
    refine norm_setIntegral_le_of_norm_le_const hf.measure_lt_top ?_
    intro x _
    rw [Real.norm_eq_abs]
    exact integral_difference_le he hf (hc.comp (continuous_const.sub continuous_id))
      fun y => hb (x - y)
  refine (abs_sub_le _ (∫ x in F, q E x) _).trans ((add_le_add h1 h2).trans_eq ?_)
  ring

theorem pairMoment_translate (K : Set (Model.X n)) (f : Model.X n → ℝ) (a : Model.X n) :
    pairMoment ((fun x => x+a) '' K) f = pairMoment K f := by
  have he : MeasurableEmbedding (fun x => x + a) :=
    (MeasurableEquiv.addRight a).measurableEmbedding
  simp only [pairMoment, (measurePreserving_add_right volume a).setIntegral_image_emb he,
    add_sub_add_right_eq_sub]

private theorem projectedMoment_pos (hk : IsCompact K)
    {f : Model.X n → ℝ} (hf : Continuous f) (hn : ∀ x, 0 ≤ f x)
    {x : Model.X n} (hx : x ∈ interior K) (hp : 0 < f x) :
    0 < ∫ z in K, f z := by
  rw [setIntegral_pos_iff_support_of_nonneg_ae (Eventually.of_forall hn)
    (hf.continuousOn.integrableOn_compact hk)]
  have ho : IsOpen ({z | 0 < f z} ∩ interior K) :=
    (isOpen_lt continuous_const hf).inter isOpen_interior
  refine (ho.measure_pos volume ⟨x,hp,hx⟩).trans_le (measure_mono ?_)
  exact fun z hz => ⟨(show 0 < f z from hz.1).ne', interior_subset hz.2⟩

/-- The squared projection has positive pair moment in any unit direction
as soon as a compact set has interior. -/
theorem pairMoment_sq_pos (hk : IsCompact K) (hi : (interior K).Nonempty)
    {v : Model.X n} (hv : ‖v‖ = 1) :
    0 < pairMoment K (fun z => inner ℝ v z ^ 2) := by
  obtain ⟨x, hx⟩ := hi
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
  let y := x + (r/2) • v
  have hy : y ∈ interior K := by
    apply hball
    rw [mem_ball, dist_eq_norm, show y - x = (r/2) • v from add_sub_cancel_left _ _,
      norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < r/2), hv]
    linarith
  have hf : Continuous (fun z : Model.X n => inner ℝ v z ^ 2) :=
    (continuous_const.inner continuous_id).pow 2
  unfold pairMoment
  refine projectedMoment_pos hk (projectedMoment_continuous hk hf)
    (fun z => integral_nonneg fun w => sq_nonneg _) hy ?_
  refine projectedMoment_pos hk (hf.comp (continuous_const.sub continuous_id))
    (fun z => sq_nonneg _) hx ?_
  change 0 < inner ℝ v (y - x) ^ 2
  rw [show y - x = (r/2) • v from add_sub_cancel_left _ _, real_inner_smul_right,
    real_inner_self_eq_norm_sq, hv]
  positivity

private theorem pairMoment_change (hk : IsCompact K)
    {A : Model.X n ≃L[ℝ] Model.X n} (hA : MeasurePreserving A volume volume)
    {f g : Model.X n → ℝ} (hf : Continuous f) (hg : Continuous g) {t : ℝ}
    (h : ∀ x ∈ K, ∀ y ∈ K, f (A x - A y) = f (x-y) + t * g (x-y)) :
    pairMoment (A '' K) f = pairMoment K f + t * pairMoment K g := by
  have he : MeasurableEmbedding A := A.toHomeomorph.measurableEmbedding
  simp only [pairMoment, hA.setIntegral_image_emb he]
  rw [← integral_const_mul, ← integral_add
    ((projectedMoment_continuous hk hf).continuousOn.integrableOn_compact hk)
    ((projectedMoment_continuous hk hg).continuousOn.integrableOn_compact hk |>.const_mul t)]
  apply setIntegral_congr_fun hk.measurableSet
  intro x hx
  dsimp only
  have hff : IntegrableOn (fun y => f (x - y)) K volume :=
    (hf.comp (continuous_const.sub continuous_id)).continuousOn.integrableOn_compact hk
  have hgg : IntegrableOn (fun y => g (x - y)) K volume :=
    (hg.comp (continuous_const.sub continuous_id)).continuousOn.integrableOn_compact hk
  rw [← integral_const_mul, ← integral_add hff (hgg.const_mul t)]
  exact setIntegral_congr_fun hk.measurableSet (h x hx)

private theorem pairMoment_asymmetry_lower (hk : IsCompact K) (he : IsCompact E)
    (hvol : volume E = volume K)
    {f : Model.X n → ℝ} (hc : Continuous f) {B : ℝ} (hB : 0 < B)
    (hb : ∀ x, ‖f x‖ ≤ B) :
    |pairMoment E f - pairMoment K f| / (B * (volume.real K + volume.real K) + 1)
      ≤ Model.asymmetry K E := by
  unfold Model.asymmetry
  refine le_csInf ⟨_,0,rfl⟩ ?_
  rintro _ ⟨a,rfl⟩
  let T : Model.X n → Model.X n := fun z => z + a
  have ht : IsCompact (T '' K) := hk.image (continuous_id.add continuous_const)
  have emb : MeasurableEmbedding T := (MeasurableEquiv.addRight a).measurableEmbedding
  have hvol' : volume (T '' K) = volume K := by
    have h := (measurePreserving_add_right volume a).measure_preimage
      ht.measurableSet.nullMeasurableSet
    change volume (T ⁻¹' (T '' K)) = volume (T '' K) at h
    rw [preimage_image_eq _ emb.injective] at h
    exact h.symm
  have h := pairMoment_difference_le he ht hc hb
  rw [pairMoment_translate K f a, show volume.real E = volume.real K from congrArg ENNReal.toReal hvol,
    show volume.real (T '' K) = volume.real K from congrArg ENNReal.toReal hvol'] at h
  apply (div_le_iff₀ (by positivity : 0 < B * (volume.real K + volume.real K) + 1)).mpr
  change _ ≤ volume.real (symmDiff E (T '' K)) * _
  rw [mul_comm]
  exact h.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
    measureReal_nonneg)

private theorem shear_moment_truncation (hk : IsCompact K) (u v : Model.X n)
    (hu : ‖u‖ = 1) (huv : inner ℝ u v = 0) :
    ∃ (B : ℝ) (f : Model.X n → ℝ), 0 < B ∧ Continuous f ∧ (∀ x, ‖f x‖ ≤ B) ∧
      ∀ t : ℝ, |t| ≤ 1 → ∀ A : Model.X n ≃L[ℝ] Model.X n,
        (∀ x, A x = x + (t * inner ℝ v x) • u) →
        ∀ x ∈ K, ∀ y ∈ K, f (A x - A y) = f (x - y) + t * inner ℝ v (x-y) ^ 2 := by
  let g := fun z : Model.X n => inner ℝ u z * inner ℝ v z
  have hg : Continuous g :=
    (continuous_const.inner continuous_id).mul (continuous_const.inner continuous_id)
  let q := fun z : Model.X n × Model.X n =>
    |g (z.1 - z.2)| + inner ℝ v (z.1 - z.2) ^ 2
  have hq : Continuous q :=
    (hg.comp (continuous_fst.sub continuous_snd)).abs.add
      ((continuous_const.inner (continuous_fst.sub continuous_snd)).pow 2)
  obtain ⟨M, hM⟩ := (hk.prod hk).exists_bound_of_continuousOn hq.continuousOn
  let B := |M| + 1
  have hB : 0 < B := by unfold B; positivity
  let f := fun z : Model.X n => max (-B) (min B (g z))
  have hfg : ∀ z, |g z| ≤ B → f z = g z := by
    intro z hz
    exact (show max (-B) (min B (g z)) = g z by
      rw [min_eq_right (abs_le.mp hz).2, max_eq_right (abs_le.mp hz).1])
  refine ⟨B, f, hB, continuous_const.max (continuous_const.min hg), ?_, ?_⟩
  · intro x
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  intro t ht A ha x hx y hy
  have h1 : |g (x-y)| + inner ℝ v (x-y) ^ 2 ≤ B := by
    have hh := (le_abs_self (q (x,y))).trans (hM (x,y) ⟨hx,hy⟩)
    exact hh.trans ((le_abs_self M).trans (le_add_of_nonneg_right zero_le_one))
  have h2 : g (A x - A y) = g (x-y) + t * inner ℝ v (x-y) ^ 2 := by
    have hvu : inner ℝ v u = 0 := (real_inner_comm u v).trans huv
    unfold g
    rw [← map_sub, ha, inner_add_right, inner_add_right, real_inner_smul_right,
      real_inner_smul_right, real_inner_self_eq_norm_sq, hu, hvu]
    ring
  have h3 : |g (A x - A y)| ≤ B := by
    rw [h2]
    refine (abs_add_le _ _).trans ((add_le_add le_rfl ?_).trans h1)
    rw [abs_mul, abs_of_nonneg (sq_nonneg (inner ℝ v (x-y)))]
    exact mul_le_of_le_one_left (sq_nonneg _) ht
  rw [hfg _ h3, hfg _ ((le_add_of_nonneg_right (sq_nonneg _)).trans h1), h2]

/-- Along any fixed unit orthogonal shear, asymmetry modulo translations
grows at least linearly. The constant belongs to the original body and
directions, independently of the shear parameter or comparison translation. -/
theorem shear_asymmetry_lower (hK : Model.body K) (u v : Model.X n)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : inner ℝ u v = 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, |t| ≤ 1 → ∀ A : Model.X n ≃L[ℝ] Model.X n,
      MeasurePreserving A volume volume →
      (∀ x, A x = x + (t * inner ℝ v x) • u) →
      c * |t| ≤ Model.asymmetry K (A '' K) := by
  obtain ⟨B, f, hB, hf, hb, hid⟩ := shear_moment_truncation hK.1 u v hu huv
  let g := fun z : Model.X n => inner ℝ v z ^ 2
  have hg : Continuous g := (continuous_const.inner continuous_id).pow 2
  have hp : 0 < pairMoment K g := pairMoment_sq_pos hK.1 hK.2.2 hv
  refine ⟨pairMoment K g / (B * (volume.real K + volume.real K) + 1),
    by positivity, ?_⟩
  intro t ht A hA ha
  have he := hK.1.image A.continuous
  have hvol : volume (A '' K) = volume K := by
    have h := hA.measure_preimage he.measurableSet.nullMeasurableSet
    rw [preimage_image_eq _ A.injective] at h
    exact h.symm
  have hm := pairMoment_change hK.1 hA hf hg (t := t) (hid t ht A ha)
  refine le_trans (le_of_eq ?_) (pairMoment_asymmetry_lower hK.1 he hvol hf hB hb)
  rw [hm, add_sub_cancel_left, abs_mul, abs_of_pos hp, div_mul_eq_mul_div,
    mul_comm (pairMoment K g)]

end Crossing.Contact
end
