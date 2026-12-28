import Frontier.AlignmentWeight
import Frontier.BVSandwich
import Frontier.NearbyAlignment
import Frontier.PerimeterMeasure
import Frontier.LayerClip
import Frontier.SignedLayer
import Frontier.ExteriorLayer

/-! Approximation of the inward truncated distance on any measurable
subset, without differentiating the distance or assuming reach. -/
open Set Filter MeasureTheory Metric
open scoped Topology ENNReal
noncomputable section
namespace Crossing.Contact.Alignment
variable {n : ℕ} {K D E : Set (Model.X n)} {u p : Model.X n}
    {f : Model.X n → ℝ} {r R ε : ℝ}

structure RayTest (K : Set (Model.X n)) (u : Model.X n) (f : Model.X n → ℝ) : Prop where
  smooth : ContDiff ℝ 1 f
  compact : HasCompactSupport f
  nonneg : ∀ x, 0 ≤ f x
  small : ∀ x, f x ≤ weight K u x
  zero : ∀ x ∉ shift K u, f x = 0

theorem RayTest.le_one (h : RayTest K u f) (x) : f x ≤ 1 :=
  (h.small x).trans (min_le_left _ _)

theorem RayTest.integ (h : RayTest K u f) : Integrable f volume :=
  h.smooth.continuous.integrable_of_hasCompactSupport h.compact

private theorem smooth_staircase {w : Model.X n → ℝ}
    (hw : Continuous w) (hw₀ : ∀ x, 0 ≤ w x) (he : 0 < ε) (N : ℕ) :
    ∃ g : Model.X n → ℝ, ContDiff ℝ 1 g ∧ ∀ x, 0 ≤ g x ∧
      g x ≤ min (N*ε) (w x) ∧ min (((N:ℝ)+2)*ε) (w x) ≤ g x + 2*ε := by
  induction N with
  | zero =>
    refine ⟨fun _ => 0, contDiff_const, fun x => ?_⟩
    simp [min_eq_left (hw₀ x)]
  | succ k ih =>
    obtain ⟨g,hg,hb⟩ := ih
    obtain ⟨φ,hφ,hbφ,hsφ,hkφ⟩ := exists_contDiff_support_eq_eq_one_iff (n := 1)
      (isOpen_lt (continuous_const (y := ((k:ℝ)+1)*ε)) hw)
      (isClosed_le (continuous_const (y := ((k:ℝ)+1+1)*ε)) hw) (by
        intro x hx
        exact lt_of_lt_of_le (by linarith only [he] : (k+1:ℝ)*ε < (k+1+1:ℝ)*ε) hx)
    refine ⟨fun x => g x + ε * φ x,hg.add (contDiff_const.mul hφ),fun x => ?_⟩
    have hp : φ x ∈ Icc 0 1 := hbφ ⟨x,rfl⟩
    obtain ⟨h₀,h₁,h₂⟩ := hb x
    simp only [Nat.cast_succ]
    refine ⟨add_nonneg h₀ (mul_nonneg he.le hp.1),?_,?_⟩
    · by_cases h : (k+1:ℝ)*ε < w x
      · rw [min_eq_left h.le]
        linarith only [h₁.trans (min_le_left _ _),mul_le_mul_of_nonneg_left hp.2 he.le]
      · have hz : φ x = 0 := by
          by_contra h'
          have hx : x ∈ Function.support φ := h'
          rw [hsφ] at hx
          exact h hx
        rw [hz,mul_zero,add_zero]
        exact h₁.trans (min_le_min_right _ (by linarith only [he]))
    · by_cases h : (k+2:ℝ)*ε ≤ w x
      · rw [min_eq_left h] at h₂
        rw [(hkφ x).mp (by change (k+1+1:ℝ)*ε ≤ w x; linarith only [h]), mul_one]
        exact (min_le_left _ _).trans (by linarith only [h₂])
      rw [min_eq_right (le_of_not_ge h)] at h₂
      exact (min_le_right _ _).trans (by linarith only [h₂,mul_nonneg he.le hp.1])

theorem exists_ray_test (hn : 1 ≤ n) (hk : Model.body K) (hd : MeasurableSet D)
    (hs : D ⊆ shift K u) (he : 0 < ε) :
    ∃ f, RayTest K u f ∧ (∫ x, f x) ≤ volume.real D + ε ∧
      (∫ x in D, weight K u x) ≤ (∫ x in D, f x) + (2*volume.real D + 1) * ε := by
  let w := fun x => min 1 (max 0 (-signedSupport K (x-u)))
  have hw : Continuous w :=
    continuous_const.min (continuous_const.max
      (((continuous_signedSupport hn hk).comp (continuous_id.sub continuous_const)).neg))
  have hw₀ (x) : 0 ≤ w x := le_min zero_le_one (le_max_left _ _)
  have hw₁ (x) : w x ≤ weight K u x :=
    min_le_min le_rfl (max_le (abs_nonneg _) (neg_le_abs _))
  have hw₂ (x) (hx : x ∈ shift K u) : weight K u x = w x := by
    have h := (signedSupport_nonpos_iff hn hk).mpr (show x-u ∈ K from hx)
    simp only [weight, w, abs_of_nonpos h, max_eq_right (neg_nonneg.mpr h)]
  obtain ⟨N,hN⟩ := exists_nat_gt (1/ε)
  obtain ⟨g,hg,hb⟩ := smooth_staircase hw hw₀ he N
  have hdf := ne_top_of_le_ne_top
    ((shift_volume hk.1.measurableSet u).trans_ne hk.1.measure_ne_top) (measure_mono hs)
  obtain ⟨J,U,φ,hJ,hJD,hDU,hU,hUf,hJε,hUε,hφ,hc,hbφ,hj,hu⟩ :=
    indicator_smooth_sandwich hd hdf he
  let a := fun x => φ x * g x
  have ha : RayTest K u a := by
    have hs' (x) : a x ≤ w x := (mul_le_of_le_one_left (hb x).1 (hbφ x).2).trans
      ((hb x).2.1.trans (min_le_right _ _))
    have hz (x) : 0 ≤ a x := mul_nonneg (hbφ x).1 (hb x).1
    refine ⟨hφ.mul hg,hc.mul_right,hz,fun x => (hs' x).trans (hw₁ x),fun x hx => ?_⟩
    have h : 0 < signedSupport K (x-u) :=
      lt_of_not_ge (mt (signedSupport_nonpos_iff hn hk).mp hx)
    exact le_antisymm ((hs' x).trans ((min_le_right _ _).trans
      (max_le le_rfl (neg_nonpos.mpr h.le)))) (hz x)
  refine ⟨a,ha,?_,?_⟩
  · have h₁ : (∫ x, a x) ≤ ∫ x, U.indicator (fun _ => (1:ℝ)) x := by
      apply integral_mono ha.integ ((integrable_indicator_iff hU.measurableSet).mpr
        (integrableOn_const hUf))
      intro x
      by_cases h : x ∈ U
      · rw [indicator_of_mem h]
        exact ha.le_one _
      simp [a,h,hu x h]
    rw [integral_indicator hU.measurableSet,setIntegral_one_eq_measureReal] at h₁
    rw [measureReal_sdiff hDU hd hUf] at hUε
    linarith only [h₁,hUε]
  · let B := D \ J
    have hmB : MeasurableSet B := hd.diff hJ.measurableSet
    have hfB := ne_top_of_le_ne_top hdf (measure_mono (show B ⊆ D from sdiff_subset))
    let b := B.indicator (fun _ => (1:ℝ))
    have hib : Integrable b volume :=
      (integrable_indicator_iff hmB).mpr (integrableOn_const hfB)
    have hie : IntegrableOn (fun _ => 2*ε) D := integrableOn_const hdf
    let : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr hdf
    have h1 : (∫ x in D, weight K u x) ≤ ∫ x in D, a x + 2*ε + b x := by
      refine setIntegral_mono_on (weight_integrable hn hk u)
        ((ha.integ.integrableOn.add hie).add hib.integrableOn) hd ?_
      intro x hx
      by_cases h : x ∈ J
      · have hh := (hb x).2.2
        have ht : w x ≤ ((N:ℝ)+2)*ε :=
          (min_le_left _ _).trans (by linarith only [he,(div_lt_iff₀ he).mp hN])
        rw [min_eq_right ht] at hh
        rw [hw₂ x (hs hx), show a x = g x by simp [a,hj x h]]
        exact le_add_of_le_of_nonneg hh (indicator_nonneg (fun _ _ => zero_le_one) _)
      have ht : b x = 1 := indicator_of_mem (show x ∈ B from ⟨hx,h⟩) _
      rw [ht]
      exact (min_le_left _ _).trans (le_add_of_nonneg_left (add_nonneg (ha.nonneg x) (by positivity)))
    have h2 := setIntegral_le_integral hib (ae_of_all _ fun x =>
      indicator_nonneg (s := B) (fun _ _ => zero_le_one) x) (s := D)
    have hvol : (∫ x, b x) = volume.real D - volume.real J := by
      unfold b
      rw [integral_indicator hmB,setIntegral_one_eq_measureReal]
      exact measureReal_sdiff hJD hJ.measurableSet hdf
    rw [hvol] at h2
    have hiA : IntegrableOn (fun x => a x + 2*ε) D := ha.integ.integrableOn.add hie
    rw [integral_add hiA hib.integrableOn,

      integral_add ha.integ.integrableOn hie,setIntegral_const,smul_eq_mul] at h1

    linarith only [h1,h2,hJε]

end Crossing.Contact.Alignment
end

/-! Weak divergence on a fixed pencil of rays.  The parameter runs from
one to two, so none of the volume substitutions is singular. -/
open LiMath.Analysis
open Set Filter MeasureTheory Metric
open scoped Topology ENNReal
noncomputable section
namespace Crossing.Contact.Alignment
variable {n : ℕ} {K D E : Set (Model.X n)} {u p : Model.X n}
    {f : Model.X n → ℝ} {r R ε : ℝ}

def rayPoint (p : Model.X n) (s : ℝ) (z : Model.X n) :=
  p+s • (z-p)

def rayField (p : Model.X n) (f : Model.X n → ℝ) (s : ℝ) (z : Model.X n) :=
  f (rayPoint p s z) • (z-p)

def rayDensity (p : Model.X n) (f : Model.X n → ℝ) (x : Model.X n) :=
  (n:ℝ)* f x + fderiv ℝ f x (x-p)

theorem ray_trace (hf : ContDiff ℝ 1 f) (p : Model.X n) (s : ℝ) (z : Model.X n) :
    traceDiv (rayField p f s) z = rayDensity p f (rayPoint p s z) := by
  let x := rayPoint p s z
  let I := ContinuousLinearMap.id ℝ (Model.X n)
  have h₁ : HasFDerivAt (fun z => z-p) I z := (hasFDerivAt_id (𝕜 := ℝ) z).sub_const p
  have h₂ : HasFDerivAt (rayPoint p s) (s • I) z := (h₁.const_smul s).const_add p
  have h₃ := (hf.differentiable (by simp) x).hasFDerivAt.comp z h₂
  have h₄ : traceDiv (fun z => z-p) z = (n:ℝ) := by
    rw [traceDiv,h₁.fderiv]
    change LinearMap.trace ℝ (Model.X n) LinearMap.id = (n:ℝ)
    rw [LinearMap.trace_id]
    simp only [Model.X,finrank_euclideanSpace_fin]
  have hx : x-p = s • (z-p) := by simp [x,rayPoint]
  change traceDiv (fun y => (f ∘ rayPoint p s) y • (y-p)) z = (n:ℝ) * f x + fderiv ℝ f x (x-p)
  rw [layer_trace_product h₃.differentiableAt h₁.differentiableAt,h₄,h₃.fderiv,hx,mul_comm]
  rfl

theorem ray_derivative (hn : 1 ≤ n) (hf : ContDiff ℝ 1 f) (p z : Model.X n)
    (s : ℝ) :
    HasDerivAt (fun t : ℝ => t^n * f (rayPoint p t z))
      (s^(n-1) * rayDensity p f (rayPoint p s z)) s := by
  let x := rayPoint p s z
  have h₁ : HasDerivAt (fun t => rayPoint p t z) (z-p) s := by
    unfold rayPoint
    simpa only [one_smul] using ((hasDerivAt_id' s).smul_const (z-p)).const_add p
  have h₂ := (hf.differentiable (by simp) x).hasFDerivAt.comp_hasDerivAt s h₁
  have heq : s^n = s^(n-1) * s := by rw [← pow_succ, Nat.sub_add_cancel hn]
  convert ((hasDerivAt_id' s).pow n).mul h₂ using 1
  · rfl
  change _ = (n:ℝ)*s^(n-1)*1 * f x + s^n * fderiv ℝ f x (z-p)
  have hx : x-p = s • (z-p) := by simp [x,rayPoint]
  change s^(n-1) * ((n:ℝ)* f x + fderiv ℝ f x (x-p)) = _
  rw [hx,map_smul,smul_eq_mul,heq]
  ring

private theorem ray_bounds (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) (p : Model.X n) :
    ∃ M, (∀ s ∈ Icc (1:ℝ) 2, ∀ z, ‖rayField p f s z‖ ≤ M) ∧
      ∀ x, ‖rayDensity p f x‖ ≤ M := by
  have h₁ : rayField p f 1 = fun x => f x • (x-p) := by
    funext x
    simp [rayField,rayPoint]
  have h₂ : traceDiv (rayField p f 1) = rayDensity p f := by
    funext x
    rw [ray_trace hf]
    simp [rayPoint]
  have h₃ : ContDiff ℝ 1 (rayField p f 1) := by
    rw [h₁]
    exact hf.smul (contDiff_id.sub contDiff_const)
  have h₄ : HasCompactSupport (rayField p f 1) := by rw [h₁]; exact hc.smul_right
  let L : (Model.X n →L[ℝ] Model.X n) → ℝ :=
    fun A => LinearMap.trace ℝ (Model.X n) A.toLinearMap
  have hz : L 0 = 0 := by simp [L]
  have h₅ : HasCompactSupport (traceDiv (rayField p f 1)) := (h₄.fderiv ℝ).comp_left hz
  obtain ⟨A,hA⟩ := h₄.exists_bound_of_continuous h₃.continuous
  obtain ⟨B,hB⟩ := h₅.exists_bound_of_continuous (traceDiv_continuous_C1 h₃)
  rw [h₂] at hB
  refine ⟨max A B,fun s hs z => ?_,fun x => (hB x).trans (le_max_right _ _)⟩
  have hi : s • rayField p f s z = rayField p f 1 (rayPoint p s z) := by
    rw [h₁]
    simp only [rayField,rayPoint,add_sub_cancel_left,smul_comm s]
  have hm := hA (rayPoint p s z)
  rw [← hi,norm_smul,Real.norm_of_nonneg (zero_le_one.trans hs.1)] at hm
  exact (le_mul_of_one_le_left (norm_nonneg _) hs.1).trans (hm.trans (le_max_left _ _))

variable {μ : Measure (Model.X n)}

private theorem ray_integrable [IsFiniteMeasure μ] {M : ℝ}
    {G : ℝ → Model.X n → ℝ} (hg : Continuous (Function.uncurry G))
    (hb : ∀ s ∈ Icc (1:ℝ) 2, ∀ z, ‖G s z‖ ≤ M) :
    Integrable (Function.uncurry (fun s z => s^(n-1) * G s z))
      ((volume.restrict (Icc (1:ℝ) 2)).prod μ) := by
  have hm : ∀ᵐ z ∂((volume.restrict (Icc (1:ℝ) 2)).prod μ), z.1 ∈ Icc (1:ℝ) 2 := by
    rw [Measure.ae_prod_iff_ae_ae (measurable_fst measurableSet_Icc)]
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    exact Eventually.of_forall fun _ => hs
  refine (integrable_const ((2:ℝ)^(n-1) * M)).mono'
    (((continuous_fst.pow (n-1)).mul hg).aestronglyMeasurable) ?_
  filter_upwards [hm] with z hz
  change ‖z.1^(n-1) * G z.1 z.2‖ ≤ _
  rw [norm_mul,norm_pow,Real.norm_of_nonneg (zero_le_one.trans hz.1)]
  exact mul_le_mul (pow_le_pow_left₀ (zero_le_one.trans hz.1) hz.2 _) (hb _ hz _)
    (norm_nonneg _) (by positivity)

private theorem ray_gauss (hn : 1 ≤ n) (he : Model.finitePerimeter E) (hv : volume E ≠ ⊤)
    (hm : IsPerimeterMeasure E μ) {V : Model.X n → Model.X n} {M : ℝ}
    (hV : ContDiff ℝ 1 V) (hi : IntegrableOn (traceDiv V) E) (hB : ∀ y, ‖V y‖ ≤ M) :
    (∫ z in E, traceDiv V z) ≤ ∫ z, ‖V z‖ ∂μ := by
  obtain ⟨σ,hs⟩ := exists_fluxBoundary hn he hv
  have hk : Measurable (fun x => -‖V x‖) := hV.continuous.norm.neg.measurable
  have h₁ (x) : |-‖V x‖| ≤ M := by simpa using hB x
  have h₂ (x ν) (hν : ‖ν‖ = 1) : -‖V x‖ + inner ℝ ν (V x) ≤ 0 := by
    have h := (le_abs_self _).trans (abs_real_inner_le_norm ν (V x))
    rw [hν,one_mul] at h
    linarith only [h]
  have h := hs.pairing he hV hi hB hk h₁ h₂
  rw [← integral_map measurable_fst.aemeasurable hk.aestronglyMeasurable,
    (hs.first he).unique hm he,integral_neg,zero_mul] at h
  linarith only [h]

theorem ray_flux (hn : 1 ≤ n) (he : Model.finitePerimeter E) (hv : volume E ≠ ⊤)
    (hm : IsPerimeterMeasure E μ) (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f)
    (p : Model.X n) {W : Model.X n → ℝ} (hw : Integrable W μ)
    (hb : ∀ z, (∫ s in Icc (1:ℝ) 2, s^(n-1) * ‖rayField p f s z‖) ≤ W z) :
    (∫ z in E, (2:ℝ)^n * f ((2:ℝ) • z-p) - f z) ≤ ∫ z, W z ∂μ := by
  let : IsFiniteMeasure μ := ⟨hm.total.trans_lt he.2⟩
  let : IsFiniteMeasure (volume.restrict E) := isFiniteMeasure_restrict.mpr hv
  let I := Icc (1:ℝ) 2
  let V := fun s z => s^(n-1) * rayDensity p f (rayPoint p s z)
  let H := fun s z => s^(n-1) * ‖rayField p f s z‖
  obtain ⟨M,hM,hD⟩ := ray_bounds hf hc p
  have hd : Continuous (rayDensity p f) :=
    (continuous_const.mul hf.continuous).add
      ((hf.continuous_fderiv one_ne_zero).clm_apply (continuous_id.sub continuous_const))
  have hV : Integrable (Function.uncurry V) ((volume.restrict I).prod (volume.restrict E)) := by
    refine ray_integrable (G := fun s z => rayDensity p f (rayPoint p s z)) (M := M)
      (hd.comp ?_) (fun _ _ _ => hD _)
    exact continuous_const.add (continuous_fst.smul (continuous_snd.sub continuous_const))
  have hH : Integrable (Function.uncurry H) ((volume.restrict I).prod μ) := by
    refine ray_integrable (G := fun s z => ‖rayField p f s z‖) (M := M)
      ?_ (fun s hs z => by simpa only [norm_norm] using hM s hs z)
    have hf' := hf.continuous
    unfold Function.uncurry rayField rayPoint
    fun_prop
  have ht (z : Model.X n) : (∫ s in I, V s z) = (2:ℝ)^n * f ((2:ℝ) • z-p) - f z := by
    have hC : Continuous (fun s => V s z) :=
      (continuous_id.pow _).mul (hd.comp
        (continuous_const.add (continuous_id.smul continuous_const)))
    unfold I
    rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (by norm_num : (1:ℝ) ≤ 2),
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => ray_derivative hn hf p z s)
        (hC.intervalIntegrable 1 2)]
    have hx : rayPoint p 2 z = (2:ℝ) • z-p := by unfold rayPoint; module
    simp [hx,show rayPoint p 1 z = z by simp [rayPoint]]
  calc
    _ = ∫ z in E, ∫ s in I, V s z := integral_congr_ae (Eventually.of_forall fun z => (ht z).symm)
    _ = ∫ s in I, ∫ z in E, V s z := (integral_integral_swap (f := V) hV).symm
    _ ≤ ∫ s in I, ∫ z, H s z ∂μ := by
      refine setIntegral_mono_on hV.integral_prod_left hH.integral_prod_left
        measurableSet_Icc ?_
      intro s hs
      have hC : ContDiff ℝ 1 (rayField p f s) := by
        unfold rayField rayPoint
        fun_prop

      have hI : IntegrableOn (traceDiv (rayField p f s)) E := by
        refine (integrable_const M).mono' (traceDiv_continuous_C1 hC).aestronglyMeasurable ?_
        exact Eventually.of_forall fun x => by rw [ray_trace hf]; exact hD _
      have h := ray_gauss hn he hv hm hC hI (hM s hs)
      simp_rw [ray_trace hf] at h
      unfold V H
      rw [integral_const_mul,integral_const_mul]
      exact mul_le_mul_of_nonneg_left h (pow_nonneg (zero_le_one.trans hs.1) _)
    _ = ∫ z, (∫ s in I, H s z) ∂μ := integral_integral_swap (f := H) hH
    _ ≤ _ := integral_mono hH.integral_prod_right hw hb

end Crossing.Contact.Alignment
end

/-! A ray crossing an interior point of depth w has amplitude O(w)
and parameter length O(w). This supplies the square weight in the
surface term with no regularity assumption on the convex body. -/
open scoped RealInnerProductSpace
open Set Filter MeasureTheory Metric
open scoped Topology ENNReal
noncomputable section
namespace Crossing.Contact.Alignment
variable {n : ℕ} {K D E : Set (Model.X n)} {u p : Model.X n}
    {f : Model.X n → ℝ} {r R ε : ℝ}

def inwardFactor (n : ℕ) (r R : ℝ) : ℝ := 2^(n-1) * 4 * R / r

theorem ray_depth (hn : 1 ≤ n) (hk : Model.body K)
    (hr : 0 < r) (hr' : r ≤ 1) (hp : signedSupport K (p-u) ≤ -r)
    {s : ℝ} (hs : s ∈ Icc (1:ℝ) 2) {z : Model.X n} (hz : rayPoint p s z ∈ shift K u) :
    z ∈ shift K u ∧ weight K u (rayPoint p s z) ≤ 2 * weight K u z ∧
      s ≤ 1 + 2 * weight K u z / r := by
  let x := rayPoint p s z
  have hx : signedSupport K (x-u) ≤ 0 := (signedSupport_nonpos_iff hn hk).mpr hz
  obtain ⟨ν,hν⟩ := signedSupport_max hn hk (z-u)
  have h₁ := signedSupport_lower hk hν (x-u)
  have h₂ := signedSupport_lower hk hν (p-u)
  have heq : x-u-(z-u) = -((s-1) • (p-u-(z-u))) := by unfold x rayPoint; module
  rw [heq,inner_neg_right,real_inner_smul_right] at h₁
  have h₃ := mul_le_mul_of_nonneg_left (h₂.trans
    (sub_le_sub hp le_rfl)) (sub_nonneg.mpr hs.1)
  have h₄ : s * signedSupport K (z-u) ≤ signedSupport K (x-u) - (s-1)*r := by
    linarith only [h₁,h₃]
  have h₅ := mul_nonneg (sub_nonneg.mpr hs.1) hr.le
  have h₆ : signedSupport K (z-u) ≤ 0 :=
    nonpos_of_mul_nonpos_right (h₄.trans (sub_nonpos.mpr (hx.trans h₅)))
      (zero_lt_one.trans_le hs.1)
  refine ⟨(signedSupport_nonpos_iff hn hk).mp h₆,?_⟩
  change weight K u x ≤ _ ∧ _
  unfold weight
  rw [abs_of_nonpos hx,abs_of_nonpos h₆]
  by_cases h : 1 ≤ -signedSupport K (z-u)
  · rw [min_eq_left h]
    refine ⟨(min_le_left _ _).trans (by norm_num),?_⟩
    rw [← sub_le_iff_le_add',le_div_iff₀ hr]
    nlinarith only [mul_le_mul_of_nonneg_right hs.2 hr.le,hr',hr]
  rw [min_eq_right (le_of_not_ge h)]
  have h₇ := mul_le_mul_of_nonpos_right hs.2 h₆
  refine ⟨(min_le_right _ _).trans (by linarith only [h₄,h₅,h₇]),?_⟩
  rw [← sub_le_iff_le_add',le_div_iff₀ hr]
  linarith only [h₄,hx,h₇]

theorem ray_weighted (hn : 1 ≤ n) (hk : Model.body K)
    (hr : 0 < r) (hr' : r ≤ 1) (hp : signedSupport K (p-u) ≤ -r)
    (hR : 0 ≤ R) (hdiam : ∀ x ∈ K, ∀ y ∈ K, ‖x-y‖ ≤ R)
    (hf : RayTest K u f) (z : Model.X n) :
    (∫ s in Icc (1:ℝ) 2, s^(n-1) * ‖rayField p f s z‖) ≤
      inwardFactor n r R * weight K u z ^ 2 := by
  let w := weight K u z
  have hw : 0 ≤ w := weight_nonneg K u z
  let I := Icc (1:ℝ) 2
  let J := Icc (1:ℝ) (1 + 2*w/r)
  let A := (2:ℝ)^(n-1) * (2*w*R)
  have ha : 0 ≤ A := by unfold A; positivity
  let g := fun s => s^(n-1) * ‖rayField p f s z‖
  have hC : Continuous g := by
    have h := hf.smooth.continuous
    unfold g rayField rayPoint
    fun_prop
  have hi : Integrable (J.indicator (fun _ => A)) volume :=
    (integrable_indicator_iff measurableSet_Icc).mpr
      continuousOn_const.integrableOn_Icc
  have hnn (s) : 0 ≤ J.indicator (fun _ => A) s := indicator_nonneg (fun _ _ => ha) _
  have hb (s) (hs : s ∈ I) : g s ≤ J.indicator (fun _ => A) s := by
    by_cases h : f (rayPoint p s z) = 0
    · simpa [g,rayField,h] using hnn s
    have hx : rayPoint p s z ∈ shift K u := by
      by_contra h'
      exact h (hf.zero _ h')
    obtain ⟨hz,h₁,h₂⟩ := ray_depth hn hk hr hr' hp hs hx
    have hd : ‖z-p‖ ≤ R := by
      have h' : p-u ∈ K := (signedSupport_nonpos_iff hn hk).mp
        (hp.trans (neg_nonpos.mpr hr.le))
      simpa only [sub_sub_sub_cancel_right] using hdiam (z-u) hz (p-u) h'
    rw [indicator_of_mem (show s ∈ J from ⟨hs.1,h₂⟩)]
    unfold g rayField A
    rw [norm_smul,Real.norm_of_nonneg (hf.nonneg _)]
    exact mul_le_mul (pow_le_pow_left₀ (zero_le_one.trans hs.1) hs.2 _)
      (mul_le_mul ((hf.small _).trans h₁) hd (norm_nonneg _) (by positivity))
        (mul_nonneg (hf.nonneg _) (norm_nonneg _)) (by positivity)
  have h := (setIntegral_mono_on hC.continuousOn.integrableOn_Icc hi.integrableOn
    measurableSet_Icc hb).trans (setIntegral_le_integral hi (Eventually.of_forall hnn))
  rw [integral_indicator measurableSet_Icc,setIntegral_const,smul_eq_mul,Real.volume_real_Icc,
    add_sub_cancel_left,max_eq_left (by positivity)] at h
  refine h.trans_eq ?_
  change 2*w/r * A = inwardFactor n r R * w^2
  unfold A inwardFactor
  ring

variable {μ : Measure (Model.X n)}

theorem ray_integral_le (hn : 1 ≤ n) (hk : Model.body K)
    (hr : 0 < r) (hr' : r ≤ 1) (hp : signedSupport K (p-u) ≤ -r)
    (hR : 0 ≤ R) (hdiam : ∀ x ∈ K, ∀ y ∈ K, ‖x-y‖ ≤ R)
    (he : Model.finitePerimeter E) (hv : volume E ≠ ⊤)
    (hm : IsPerimeterMeasure E μ) (hf : RayTest K u f) :
    (∫ z in E, (2:ℝ)^n * f ((2:ℝ) • z-p) - f z) ≤
      inwardFactor n r R * boundary K μ u := by
  let : IsFiniteMeasure μ := ⟨hm.total.trans_lt he.2⟩
  rw [boundary,← integral_const_mul]
  exact ray_flux hn he hv hm hf.smooth hf.compact p
    ((weight_sq_integrable hn hk u).const_mul _) (ray_weighted hn hk hr hr' hp hR hdiam hf)

end Crossing.Contact.Alignment
end

/-! Average the same half-ray estimate over all admissible centres.
The reflected overlap is controlled by the square of the missing volume. -/
open Set Filter MeasureTheory Metric
open scoped Topology ENNReal
noncomputable section
namespace Crossing.Contact.Alignment
variable {n : ℕ} {K D E : Set (Model.X n)} {u p : Model.X n}
    {f : Model.X n → ℝ} {r R ε : ℝ}

variable {μ : Measure (Model.X n)}

private theorem ray_change (hn : 1 ≤ n) (hk : Model.body K)
    (hr : 0 < r) (hr' : r ≤ 1) (hp : signedSupport K (p-u) ≤ -r)
    (hR : 0 ≤ R) (hdiam : ∀ x ∈ K, ∀ y ∈ K, ‖x-y‖ ≤ R)
    (he : Model.finitePerimeter E) (hv : volume E ≠ ⊤)
    (hm : IsPerimeterMeasure E μ) (hf : RayTest K u f) :
    (∫ z in shift K u \ E, f z) ≤ inwardFactor n r R * boundary K μ u +
      (2:ℝ)^n * ∫ z in shift K u \ E, f ((2:ℝ) • z-p) := by
  let A := shift K u \ E
  have hd : Disjoint E A := disjoint_left.mpr fun _ hx h => h.2 hx
  have hA : MeasurableSet A := (shift_measurable hk.1.measurableSet u).diff he.1
  have ha : volume A ≠ ⊤ := ne_top_of_le_ne_top
    ((shift_volume hk.1.measurableSet u).trans_ne hk.1.measure_ne_top)
    (measure_mono sdiff_subset)
  let g := fun z => f ((2:ℝ) • z-p)
  have hC : Continuous g := by
    have h := hf.smooth.continuous
    unfold g
    fun_prop

  have hi (B : Set (Model.X n)) (hB : volume B ≠ ⊤) : IntegrableOn g B := by
    refine (integrableOn_const (C := (1:ℝ)) hB).mono'
      hC.aestronglyMeasurable (Eventually.of_forall fun z => ?_)
    change ‖f _‖ ≤ 1
    rw [Real.norm_of_nonneg (hf.nonneg _)]
    exact hf.le_one _
  have hU : shift K u ⊆ E ∪ A := by
    intro y hy
    by_cases h : y ∈ E
    · exact Or.inl h
    exact Or.inr ⟨hy,h⟩
  have hg (z) (hz : z ∉ E ∪ A) : g z = 0 := by
    apply hf.zero
    intro h
    have hx : rayPoint p 2 z = (2:ℝ) • z-p := by unfold rayPoint; module
    rw [← hx] at h
    exact hz (hU (ray_depth hn hk hr hr' hp (by constructor <;> norm_num) h).1)
  have hfg : (2:ℝ)^n * ((∫ z in E, g z) + ∫ z in A, g z) =
      (∫ z in E, f z) + ∫ z in A, f z := by
    rw [← setIntegral_union hd hA (hi E hv) (hi A ha),
      ← setIntegral_union hd hA hf.integ.integrableOn hf.integ.integrableOn,
      setIntegral_eq_integral_of_forall_compl_eq_zero hg,
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz => hf.zero z (mt (@hU z) hz))]
    unfold g
    rw [Measure.integral_comp_smul_of_nonneg (hR := by norm_num) volume (fun z => f (z-p)) 2,
      integral_sub_right_eq_self f p,smul_eq_mul]
    simp only [Model.X,finrank_euclideanSpace_fin]
    field_simp
  have h := ray_integral_le hn hk hr hr' hp hR hdiam he hv hm hf
  change (∫ z in E, (2:ℝ)^n * g z - f z) ≤ _ at h
  rw [integral_sub ((hi E hv).const_mul _) hf.integ.integrableOn,integral_const_mul] at h
  change (∫ z in A, f z) ≤ _ + (2:ℝ)^n * ∫ z in A, g z
  linarith only [h,hfg]

private theorem reflection_le {B : Set (Model.X n)} (hB : MeasurableSet B)
    (hf : RayTest K u f) (x : Model.X n) :
    (∫ z in B, f (x-z)) ≤ ∫ y, f y := by
  let C := (fun z => x-z) ⁻¹' B
  have hC : MeasurableSet C := (measurable_const.sub measurable_id) hB
  have h (z) : B.indicator (fun z => f (x-z)) z = C.indicator f (x-z) := by
    by_cases hz : z ∈ B <;> simp [C,hz]
  rw [← integral_indicator hB,funext h, integral_sub_left_eq_self _ volume x,
    integral_indicator hC]
  exact setIntegral_le_integral hf.integ (Eventually.of_forall hf.nonneg)

def anchors (n : ℕ) (r : ℝ) := ball (0 : Model.X n) (r/2)

theorem anchor_pos (hr : 0 < r) (n : ℕ) : 0 < volume.real (anchors n r) :=
  ENNReal.toReal_pos (measure_ball_pos _ _ (half_pos hr)).ne' measure_ball_ne_top

theorem overlap_bound (hn : 1 ≤ n) (hk : Model.body K)
    (hr : 0 < r) (hb : closedBall p r ⊆ K)
    (hR : 0 ≤ R) (hdiam : ∀ x ∈ K, ∀ y ∈ K, ‖x-y‖ ≤ R)
    (he : Model.finitePerimeter E) (hv : volume E ≠ ⊤)
    (hm : IsPerimeterMeasure E μ) (hf : RayTest K u f) :
    volume.real (anchors n r) * (∫ z in shift K u \ E, f z) ≤
      volume.real (anchors n r) * (inwardFactor n (min 1 (r/2)) R * boundary K μ u) +
        (2:ℝ)^n * (volume.real (shift K u \ E) * ∫ z, f z) := by
  let A := shift K u \ E
  let B := anchors n r
  let ρ := min 1 (r/2)
  let H := fun v z => f ((2:ℝ) • z - (p+u) - v)
  let C := inwardFactor n ρ R * boundary K μ u
  have hρ : 0 < ρ := lt_min one_pos (half_pos hr)
  have hA : MeasurableSet A := (shift_measurable hk.1.measurableSet u).diff he.1
  have ha : volume A ≠ ⊤ := ne_top_of_le_ne_top
    ((shift_volume hk.1.measurableSet u).trans_ne hk.1.measure_ne_top)
    (measure_mono sdiff_subset)
  have hb' : volume B ≠ ⊤ := measure_ball_ne_top
  let : IsFiniteMeasure (volume.restrict B) := isFiniteMeasure_restrict.mpr hb'
  let : IsFiniteMeasure (volume.restrict A) := isFiniteMeasure_restrict.mpr ha
  have hC : Continuous (Function.uncurry H) := by
    have h := hf.smooth.continuous
    unfold Function.uncurry H
    fun_prop

  have hi : Integrable (Function.uncurry H) ((volume.restrict B).prod (volume.restrict A)) := by
    refine (integrable_const (1:ℝ)).mono' hC.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    change ‖f _‖ ≤ 1
    rw [Real.norm_of_nonneg (hf.nonneg _)]
    exact hf.le_one _
  have hx (v) (hv' : v ∈ B) : (∫ z in A, f z) ≤ C + (2:ℝ)^n * ∫ z in A, H v z := by
    have hs : signedSupport K ((p+u+v)-u) ≤ -ρ := by
      rw [show p+u+v-u = p+v by abel]
      apply signedSupport_inball hn hk hρ
      intro x hx
      apply hb
      rw [mem_closedBall] at hx ⊢
      have h₀ : dist (p+v) p < r/2 := by
        simpa only [mem_ball, dist_eq_norm, add_sub_cancel_left, sub_zero, B, anchors] using hv'
      exact (dist_triangle x (p+v) p).trans ((add_le_add
        (hx.trans (min_le_right _ _)) h₀.le).trans (by linarith))
    have h := ray_change hn hk hρ (min_le_left _ _) hs hR hdiam he hv hm hf
    simpa only [H,sub_add_eq_sub_sub] using h
  have hj : (∫ v in B, ∫ z in A, H v z) ≤ volume.real A * ∫ z, f z := by
    rw [integral_integral_swap (f := H) hi,← smul_eq_mul,← setIntegral_const]
    exact setIntegral_mono_on hi.integral_prod_right (integrableOn_const ha) hA
      (fun z _ => reflection_le measurableSet_ball hf _)
  have h₁ := setIntegral_mono_on (integrableOn_const hb')
    ((integrableOn_const (C := C) hb').add (hi.integral_prod_left.const_mul ((2:ℝ)^n)))
    measurableSet_ball hx
  have hC' : IntegrableOn (fun _ => C) B := integrableOn_const hb'
  have hP : IntegrableOn (fun v => (2:ℝ)^n * ∫ z in A, H v z) B :=
    hi.integral_prod_left.const_mul _
  change (∫ _ in B, ∫ z in A, f z) ≤ ∫ v in B, C + (2:ℝ)^n * ∫ z in A, H v z at h₁

  have hq : (∫ v in B, (2:ℝ)^n * ∫ z in A, H v z) = (2:ℝ)^n * ∫ v in B, ∫ z in A, H v z :=
    integral_const_mul _ _
  rw [integral_add hC' hP, hq, setIntegral_const, setIntegral_const,
    smul_eq_mul, smul_eq_mul] at h₁
  exact h₁.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hj
    (pow_nonneg (by norm_num : (0:ℝ) ≤ 2) n)))

end Crossing.Contact.Alignment
end

/-! Same-translation inner layer in Paper I, §11.1. -/
open Set Filter MeasureTheory Metric
open scoped Topology ENNReal
noncomputable section
namespace Crossing.Contact.Alignment
variable {n : ℕ} {K D E : Set (Model.X n)} {u p : Model.X n}
    {f : Model.X n → ℝ} {r R ε : ℝ}

variable {μ : Measure (Model.X n)}

def inwardOverlap (n : ℕ) (r : ℝ) : ℝ := 2^n / volume.real (anchors n r)

theorem inwardOverlap_pos (hr : 0 < r) (n : ℕ) : 0 < inwardOverlap n r :=
  div_pos (by positivity) (anchor_pos hr n)

theorem inwardFactor_nonneg (hr : 0 < r) (hR : 0 ≤ R) (n : ℕ) :
    0 ≤ inwardFactor n r R := by
  unfold inwardFactor
  positivity

private theorem remove_ray_error {L C a d t : ℝ}
    (ha : 0 < a) (hd : 0 ≤ d) (ht : 0 < t)
    (h : ∀ ε : ℝ, 0 < ε → a * L ≤ a * C + t * (d * (d + ε)) + a * ((2*d+1) * ε)) :
    L ≤ C + t / a * d ^ 2 := by
  have h₁ : a * L ≤ a * C + t * d ^ 2 := by
    by_contra! h'
    let M := t * d + a * (2*d+1)
    have hM : 0 < M := by unfold M; positivity
    let ε := (a*L - (a*C + t*d^2)) / (2*M)
    have he : 0 < ε := div_pos (sub_pos.mpr h') (by positivity)
    have h₂ : ε * (2*M) = a*L - (a*C + t*d^2) := div_mul_cancel₀ _ (by positivity)
    unfold M at h₂
    linarith only [h ε he,h₂,h']
  apply (mul_le_mul_iff_right₀ ha).mp
  rw [mul_add,← mul_assoc a (t / a),mul_div_cancel₀ _ ha.ne']
  exact h₁

theorem inner_layer_missing (hn : 1 ≤ n) (hk : Model.body K)
    (hr : 0 < r) (hb : closedBall p r ⊆ K)
    (hR : 0 ≤ R) (hdiam : ∀ x ∈ K, ∀ y ∈ K, ‖x-y‖ ≤ R)
    (he : Model.finitePerimeter E) (hv : volume E ≠ ⊤)
    (hm : IsPerimeterMeasure E μ) (u : Model.X n) :
    (∫ x in shift K u \ E, weight K u x) ≤
      inwardFactor n (min 1 (r/2)) R * boundary K μ u +
        inwardOverlap n r * volume.real (shift K u \ E)^2 := by
  let A := shift K u \ E
  have hd : MeasurableSet A := (shift_measurable hk.1.measurableSet u).diff he.1
  apply remove_ray_error (anchor_pos hr n) measureReal_nonneg (by positivity : 0 < (2:ℝ)^n)
  intro ε he'
  obtain ⟨f,hf,h₁,h₂⟩ := exists_ray_test hn hk hd
    (show A ⊆ shift K u from sdiff_subset) he'
  refine (mul_le_mul_of_nonneg_left h₂ (anchor_pos hr n).le).trans ?_
  rw [mul_add]
  exact add_le_add (le_trans (overlap_bound hn hk hr hb hR hdiam he hv hm hf)
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left h₁ measureReal_nonneg) (by positivity)))) le_rfl

/-- Only the upper diameter bound and lower inradius enter the constants.
There is no convexity, boundedness or first-moment hypothesis on E. -/
theorem inner_layer_le (hn : 1 ≤ n) (hk : Model.body K)
    (hr : 0 < r) (hb : closedBall p r ⊆ K)
    (hR : 0 ≤ R) (hdiam : ∀ x ∈ K, ∀ y ∈ K, ‖x-y‖ ≤ R)
    (he : Model.finitePerimeter E) (hv : volume E ≠ ⊤)
    (hm : IsPerimeterMeasure E μ) (u : Model.X n) :
    (∫ x in shift K u \ E, weight K u x) ≤
      inwardFactor n (min 1 (r/2)) R * boundary K μ u +
        inwardOverlap n r * mass K E u ^ 2 := by
  have htf := (shift_volume hk.1.measurableSet u).trans_ne hk.1.measure_ne_top
  have hfin : volume (symmDiff E (shift K u)) ≠ ⊤ :=
    ne_top_of_le_ne_top (measure_union_lt_top hv.lt_top htf.lt_top).ne
      (measure_mono symmDiff_subset_union)
  have hd : volume.real (shift K u \ E) ≤ mass K E u :=
    measureReal_mono (fun _ hx => Or.inr hx) hfin
  exact (inner_layer_missing hn hk hr hb hR hdiam he hv hm u).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ measureReal_nonneg hd 2) (inwardOverlap_pos hr n).le))

end Crossing.Contact.Alignment
end

open Set Filter MeasureTheory Metric
open scoped Topology ENNReal
noncomputable section
namespace Crossing.Contact.Alignment
variable {n : ℕ} {K E : Set (Model.X n)} {p : Model.X n} {r : ℝ}
variable {μ : Measure (Model.X n)} {R : ℝ}

theorem mass_sq_le_exterior (hn : 1 ≤ n) (hk : Model.body K)
    (hr : 0 < r) (hr' : r ≤ 1) (hb : closedBall p r ⊆ K)
    (he : MeasurableSet E) (hv : volume E = volume K) (u : Model.X n) :
    r * mass K E u ^ 2 ≤ 24 * n * volume.real K * ∫ y in E, outerHeight K u y := by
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
    exact mul_nonneg (mul_nonneg (by positivity) measureReal_nonneg) (integral_nonneg (fun _ => le_min zero_le_one (le_max_left _ _)))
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
  have hit := outerHeight_integrable hn hk hf u
  have hpos : ∀ y, 0 ≤ outerHeight K u y := fun _ => le_min zero_le_one (le_max_left _ _)
  have hsub : D \ B ⊆ E := sdiff_subset.trans sdiff_subset
  have hl : volume.real (D \ B) * (s*r) ≤ ∫ y in E, outerHeight K u y := by
    have hlow : ∀ y ∈ D \ B, s*r ≤ outerHeight K u y := by
      intro y hy
      have hgt : ¬ signedSupport K (y-u) ≤ s*r := hy.2
      exact le_min ((mul_le_mul_of_nonneg_right hs.2.le hr.le).trans (by simpa using hr'))
        ((lt_of_not_ge hgt).le.trans (le_max_right _ _))
    have hw := setIntegral_mono_on (integrableOn_const (C := s*r)
      (ne_top_of_le_ne_top hf (measure_mono hsub))) (hit.mono_set hsub) (hD.diff hB) hlow
    rw [setIntegral_const,smul_eq_mul] at hw
    exact hw.trans (setIntegral_mono_set hit (Eventually.of_forall hpos)
      (Eventually.of_forall fun _ hy => hsub hy))
  have hw : m * (s*r) ≤ 2 * ∫ y in E, outerHeight K u y := by
    linarith only [mul_le_mul_of_nonneg_right hlarge (mul_pos hs0 hr).le,hl]
  calc
    _ = 12 * (n:ℝ) * V * (m * (s*r)) := by
      calc
        _ = 4 * r * m * (3 * n * s * V) := by rw [hid];ring
        _ = _ := by ring
    _ ≤ 12 * (n:ℝ) * V * (2 * ∫ y in E, outerHeight K u y) :=
      mul_le_mul_of_nonneg_left hw (by positivity)
    _ = _ := by unfold V;ring

theorem layer_eq_outerHeight_add (hn : 1 ≤ n) (hk : Model.body K)
    (he : MeasurableSet E) (hv : volume E ≠ ⊤) (u : Model.X n) :
    layer K E u = (∫ y in E, outerHeight K u y) +
      ∫ y in shift K u \ E, weight K u y := by
  let T := shift K u
  have ht : MeasurableSet T := shift_measurable hk.1.measurableSet _
  have htf : volume T ≠ ⊤ := (shift_volume hk.1.measurableSet u).trans_ne hk.1.measure_ne_top
  have hi (S : Set (Model.X n)) (hS : volume S ≠ ⊤) :
      IntegrableOn (weight K u) S := by
    let : IsFiniteMeasure (volume.restrict S) := isFiniteMeasure_restrict.mpr hS
    exact weight_integrable hn hk u
  have hd : Disjoint (E \ T) (T \ E) := disjoint_left.mpr fun _ h h' => h.2 h'.1
  change (∫ y in (E \ T) ∪ (T \ E), weight K u y) = _
  rw [setIntegral_union hd (ht.diff he) ((hi E hv).mono_set sdiff_subset)
    ((hi T htf).mono_set sdiff_subset)]
  congr 1
  rw [← integral_indicator (he.diff ht),← integral_indicator he]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  by_cases hy : y ∈ E
  · rw [indicator_of_mem hy]
    by_cases h : y ∈ T
    · have h' : signedSupport K (y-u) ≤ 0 := (signedSupport_nonpos_iff hn hk).mpr h
      rw [indicator_of_notMem (show y ∉ E \ T from fun h'' => h''.2 h)]
      simp [outerHeight,max_eq_left h']
    have h' : 0 < signedSupport K (y-u) :=
      lt_of_not_ge (mt (signedSupport_nonpos_iff hn hk).mp h)
    rw [indicator_of_mem (show y ∈ E \ T from ⟨hy,h⟩)]
    simp only [outerHeight,weight,abs_of_pos h',max_eq_right h'.le]
  rw [indicator_of_notMem hy,indicator_of_notMem (show y ∉ E \ T from fun h => hy h.1)]

theorem layer_le_outerHeight_boundary (hn : 1 ≤ n) (hk : Model.body K)
    (hr : 0 < r) (hr' : r ≤ 1) (hb : closedBall p r ⊆ K)
    (hR : 0 ≤ R) (hdiam : ∀ x ∈ K, ∀ y ∈ K, ‖x-y‖ ≤ R)
    (he : Model.finitePerimeter E) (hv : volume E = volume K)
    (hm : IsPerimeterMeasure E μ) (u : Model.X n) :
    layer K E u ≤ inwardFactor n (min 1 (r/2)) R * boundary K μ u +
      (1 + inwardOverlap n r * (24*n*volume.real K / r)) * ∫ y in E, outerHeight K u y := by
  have hf := hv.trans_ne hk.1.measure_ne_top
  have hs : mass K E u ^ 2 ≤ 24*n*volume.real K/r * ∫ y in E, outerHeight K u y := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hr,mul_comm]
    exact mass_sq_le_exterior hn hk hr hr' hb he.1 hv u
  rw [layer_eq_outerHeight_add hn hk he.1 hf u]
  linarith only [inner_layer_le hn hk hr hb hR hdiam he hf hm u,
    mul_le_mul_of_nonneg_left hs (inwardOverlap_pos hr n).le]

def exteriorFactor (n : ℕ) (v r R : ℝ) :=
  1 + inwardFactor n (min 1 (r/2)) R + inwardOverlap n r * (24*n*v/r)

theorem exteriorFactor_pos {v : ℝ} (hv : 0 < v) (hr : 0 < r) (hR : 0 ≤ R) (n : ℕ) :
    0 < exteriorFactor n v r R := by
  have h := inwardFactor_nonneg (lt_min one_pos (half_pos hr)) hR n
  have h' := inwardOverlap_pos hr n
  unfold exteriorFactor
  positivity

theorem three_of_exterior {v L δ : ℝ} {Y : Model.X n → Model.X n}
    (hn : 1 ≤ n) (hk : Model.body K) (hK : volume.real K = v)
    (hr : 0 < r) (hr' : r ≤ 1) (hb : closedBall p r ⊆ K)
    (hR : 0 ≤ R) (hdiam : ∀ x ∈ K, ∀ y ∈ K, ‖x-y‖ ≤ R)
    (he : Model.finitePerimeter E) (hv : volume E = volume K)
    (hm : IsPerimeterMeasure E μ)
    (ht : cost K Y u + boundary K μ u + (∫ y in E, outerHeight K u y) ≤ L * δ) :
    cost K Y u + boundary K μ u + layer K E u ≤ exteriorFactor n v r R * L * δ := by
  have h₀ := cost_nonneg K Y u
  have h₁ : 0 ≤ boundary K μ u := integral_nonneg fun _ => sq_nonneg _
  have h₂ : 0 ≤ ∫ y in E, outerHeight K u y :=
    integral_nonneg fun _ => le_min zero_le_one (le_max_left _ _)
  have hf := inwardFactor_nonneg (lt_min one_pos (half_pos hr)) hR n
  have hg : 0 ≤ inwardOverlap n r * (24*n*v/r) := by
    have hv₀ : 0 ≤ v := hK ▸ measureReal_nonneg
    have h := inwardOverlap_pos hr n
    positivity
  have h := layer_le_outerHeight_boundary hn hk hr hr' hb hR hdiam he hv hm u
  rw [hK] at h
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ht
    (show 0 ≤ exteriorFactor n v r R by unfold exteriorFactor; positivity))
  unfold exteriorFactor
  linarith only [h,mul_nonneg hf (add_nonneg h₀ h₂),mul_nonneg hg (add_nonneg h₀ h₁)]

end Crossing.Contact.Alignment
end

/-! Uniform, same-graph transfer from a single exterior estimate. -/
open Set Filter MeasureTheory Metric
open scoped Topology ENNReal
noncomputable section
namespace Crossing.Contact.NearbyGraph
open Crossing.Contact.Alignment
variable {n : ℕ} {K : Set (Model.X n)} {v c L : ℝ} {g : Model.X n → ℝ}

theorem uniform_exterior_alignment (hn : 1 ≤ n) (hk : Model.body K) (hv : 0 < v)
    (hc : 0 < c) (M : ℝ) (hL : 0 ≤ L) :
    ∃ ρ C : ℝ, 0 < ρ ∧ 0 < C ∧ ∀ {η : ℝ} (_ : η ≤ ρ)
      (h : NearbyGraph K v c M η) (μ : Measure (Model.X n)),
      IsPerimeterMeasure h.E μ →
      (∃ t, h.trunc t + boundary h.S μ t + (∫ y in h.E, outerHeight h.S t y) ≤ L * h.loss) →
      ∀ u, (∀ z, h.trunc u ≤ h.trunc z) →
        total h.S h.E h.forward μ u ≤ C * h.loss := by
  obtain ⟨p,a,ha,hi⟩ := signed_inner_ball hn hk
  let r := min a 1
  have hr : 0 < r := lt_min ha zero_lt_one
  have hr' : r ≤ 1 := min_le_right _ _
  have hr₀ : r ≤ a := min_le_left _ _
  obtain ⟨R,hR,hb⟩ := (signed_sublevel_compact hn hk 1).isBounded.subset_ball_lt 0 0
  have hR' : 0 ≤ R+R := by positivity
  obtain ⟨ρ,C,hρ,hC,h⟩ := uniform_alignment hn hk hv hc M
    (mul_nonneg (exteriorFactor_pos hv hr hR' n).le hL)
  refine ⟨min ρ r,C,lt_min hρ hr,hC,?_⟩
  intro η hη H μ hm hgood
  obtain ⟨t,ht⟩ := hgood
  apply h (hη.trans (min_le_left _ _)) H μ hm.total
  have hηr := hη.trans (min_le_right _ _)
  have hball : closedBall p r ⊆ H.S := fun _ hy => H.lower
    (le_trans (hi (closedBall_subset_closedBall hr₀ hy)) (neg_le_neg (hηr.trans hr₀)))
  have hd (x) (hx : x ∈ H.S) : ‖x‖ ≤ R := by
    simpa only [dist_zero_right] using
      (mem_ball.mp (hb (le_trans (H.upper hx) (hηr.trans hr')))).le
  have hdiam (x) (hx : x ∈ H.S) (y) (hy : y ∈ H.S) : ‖x-y‖ ≤ R+R :=
    (norm_sub_le x y).trans (add_le_add (hd x hx) (hd y hy))
  have hS : volume.real H.S = v := by
    rw [measureReal_def,H.mass,ENNReal.toReal_ofReal hv.le]
  exact ⟨t,three_of_exterior (u := t) (Y := H.forward) hn H.stationary.1 hS hr hr' hball
    hR' hdiam H.target.2.1 (H.target.2.2.trans H.mass.symm) hm ht⟩

/-- Combining 10.1 with one boundary estimate and one exterior moment
at a minimizing translation. That translation can be chosen separately
for every graph. -/
theorem uniform_exterior_at_minimum (hn : 1 ≤ n) (hv : 0 < v)
    (hg : Model.potential g) (hm : Model.convexMin g v K) (hc : 0 < c)
    (M : ℝ) (hL : 0 ≤ L) :
    ∃ ρ C : ℝ, 0 < ρ ∧ 0 < C ∧ ∀ {η : ℝ} (_ : η ≤ ρ)
      (h : NearbyGraph K v c M η) (μ : Measure (Model.X n)),
      IsPerimeterMeasure h.E μ →
      (∃ t, (∀ z, h.trunc t ≤ h.trunc z) ∧
        boundary h.S μ t + (∫ y in h.E, outerHeight h.S t y) ≤ L * h.loss) →
      ∀ u, (∀ z, h.trunc u ≤ h.trunc z) →
        total h.S h.E h.forward μ u ≤ C * h.loss := by
  obtain ⟨r,D,hr,hD,htr⟩ := uniform_trace hn hv hg hm hc M
  obtain ⟨s,C,hs,hC,ht⟩ := uniform_exterior_alignment hn hm.1 hv hc M (add_nonneg hD.le hL)
  refine ⟨min r s,C,lt_min hr hs,hC,?_⟩
  intro η hη h μ hμ hgood
  obtain ⟨t,hmin,hB⟩ := hgood
  apply ht (hη.trans (min_le_right _ _)) h μ hμ
  have hA : h.trunc t ≤ D * h.loss :=
    htr (h.enlarge (hη.trans (min_le_left _ _))) t hmin
  exact ⟨t,by linarith only [hA,hB]⟩

end Crossing.Contact.NearbyGraph
end

/-! The spatial measure at the common recentering is the perimeter
measure of the recentered competitor itself. -/
open Set MeasureTheory Metric
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K E : Set (Model.X n)} {μ : Measure (Model.X n)}

private theorem ray_perimeterIn_translate_le (E O : Set (Model.X n)) (a : Model.X n) :
    Model.perimeterIn ((fun x => x+a) '' E) O ≤ Model.perimeterIn E ((fun x => x+a) ⁻¹' O) := by
  unfold Model.perimeterIn
  refine iSup_le fun Z => iSup_le fun hz => ?_
  have ht : Model.test (fun x => Z (x+a)) ((fun x => x+a) ⁻¹' O) :=
    ⟨hz.1.comp (contDiff_id.add contDiff_const),
      hz.2.1.comp_homeomorph (Homeomorph.addRight a), fun _ hx =>
        hz.2.2.1 (tsupport_comp_subset_preimage Z (continuous_id.add continuous_const) hx),
      fun x => hz.2.2.2 _⟩
  have he : MeasurableEmbedding (fun x => x+a) :=
    (MeasurableEquiv.addRight a).measurableEmbedding
  refine le_iSup_of_le (fun x => Z (x+a)) (le_iSup_of_le ht ?_)
  rw [(measurePreserving_add_right volume a).setIntegral_image_emb he]
  simp only [Model.divField,fderiv_comp_add_right,le_refl]

theorem perimeterIn_translate (E O : Set (Model.X n)) (a : Model.X n) :
    Model.perimeterIn ((fun x => x+a) '' E) O = Model.perimeterIn E ((fun x => x+a) ⁻¹' O) := by
  refine le_antisymm (ray_perimeterIn_translate_le E O a) ?_
  have h : (fun x => x + (-a)) ⁻¹' ((fun x => x+a) ⁻¹' O) = O := by
    ext x
    simp
  simpa only [image_image,add_neg_cancel_right,image_id',h] using
    ray_perimeterIn_translate_le ((fun x => x+a) '' E) ((fun x => x+a) ⁻¹' O) (-a)

theorem IsPerimeterMeasure.recenter (hm : IsPerimeterMeasure E μ) (u : Model.X n) :
    IsPerimeterMeasure ((fun y => y-u) '' E) (μ.map (fun y => y-u)) := by
  intro O ho
  simp only [sub_eq_add_neg]
  rw [Measure.map_apply (show Measurable (fun y => y + -u) by fun_prop) ho.measurableSet,
    perimeterIn_translate]
  exact hm _ (ho.preimage (show Continuous (fun y => y + -u) by fun_prop))

theorem Alignment.centered_perimeter (hn : 1 ≤ n) (hk : Model.body K)
    (he : Model.finitePerimeter E) (hm : IsPerimeterMeasure E μ)
    (Y : Model.X n → Model.X n) (u : Model.X n) :
    let F := (fun y => y-u) '' E
    ∃ ν, IsPerimeterMeasure F ν ∧
      Alignment.total K E Y μ u = (∫ x in K, min 1 (‖Y x - x - u‖ ^ 2)) +
      volume.real (symmDiff F K) ^ 2 +
      (∫ y, (min 1 (infDist y (frontier K))) ^ 2 ∂ν) +
      ∫ y in symmDiff F K, min 1 (infDist y (frontier K)) :=
  ⟨_,hm.recenter u,Alignment.centered hn hk he.1 Y μ u⟩

end Crossing.Contact
end
