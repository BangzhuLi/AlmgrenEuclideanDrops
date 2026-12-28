import Frontier.OriginalCoreGeometry
import Frontier.OriginalCoreLocal
import Frontier.WeakAtlasTrace
import Frontier.SlopeRoot
import Frontier.MovingInverse
import Frontier.WeakLink
import Frontier.WeakCenter

/-! Transfer of the true inverse excess, its directional bound and
the local trace budget to one target representative. -/
open Set Filter MeasureTheory Metric LiMath.Analysis
open scoped Topology RealInnerProductSpace NNReal ENNReal ContDiff
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian Crossing.Alex OAI.WeakMTWTransport
open Crossing.MetricOT
variable {n : ℕ} {K E : Set (Model.X n)} {u p T : Model.X n → Model.X n}
  {φ ψ β J : Model.X n → ℝ} {H U : Model.X n → Model.X n →L[ℝ] Model.X n}
  {L B : ℝ≥0} {r b s C A M : ℝ}

theorem OriginalTransport.pull_integrable (ht : OriginalTransport K E p T φ H U)
    (hj : IntegrableOn J K volume)
    (hpos : ∀ᵐ x ∂volume.restrict K, 0 ≤ J x) :
    let j := fun y => J (T (gradient (dualValue φ) y))
    IntegrableOn j E volume ∧ (∀ᵐ y ∂volume.restrict E, 0 ≤ j y) ∧
    (∫ y in E, j y) = ∫ x in K, J x := by
  obtain ⟨_,hT⟩ := ht.inverse_lipschitz
  have hm := (hT.continuous.measurable.comp
    (gradient_measurable (dualValue φ))).aemeasurable (μ := volume.restrict E)
  unfold IntegrableOn at hj
  rw [← ht.inverse_push] at hj hpos
  exact ⟨(integrable_map_measure hj.1 hm).mp hj, ae_of_ae_map hm hpos,
    (integral_map hm hj.1).symm.trans (by rw [ht.inverse_push])⟩

theorem original_lower_form {z : Model.X n} {G : Module.End ℝ (Model.X n)}
    (hun : IsUnit G) (hsg : G.IsSymmetric)
    (hpos : ∀ w, w ≠ 0 → 0 < inner ℝ (G w) w)
    (hM : 0 < M)
    (ht : LinearMap.trace ℝ (Model.X n) ((fderiv ℝ normal z).toLinearMap * G) ≤ M)
    (v : Model.X n) :
    M⁻¹ * inner ℝ (fderiv ℝ normal z v) v ≤ inner ℝ (Ring.inverse G v) v := by
  let J := (fderiv ℝ normal z).toLinearMap
  have hsJ : J.IsSymmetric := by
    intro x y
    unfold J
    rw [(normal_deriv z).fderiv]
    change inner ℝ ((W z)⁻¹ • Crossing.Jacobian.bend z x) y =
      inner ℝ x ((W z)⁻¹ • Crossing.Jacobian.bend z y)
    rw [real_inner_smul_left,real_inner_smul_right]
    exact congrArg ((W z)⁻¹ * ·) (bend_symm z x y)
  have hJ (w) : 0 ≤ inner ℝ (J w) w := by
    unfold J
    rw [(normal_deriv z).fderiv]
    change 0 ≤ inner ℝ ((W z)⁻¹ • Crossing.Jacobian.bend z w) w
    rw [real_inner_smul_left]
    exact mul_nonneg (inv_nonneg.mpr (W_pos _).le) (Crossing.Jacobian.bend_nonneg _ _)
  have hq : 0 ≤ inner ℝ (Ring.inverse G v) v := by
    by_cases h0 : Ring.inverse G v = 0
    · simp [h0]
    have hq' := (hpos _ h0).le
    rw [← Module.End.mul_apply,Ring.mul_inverse_cancel G hun,Module.End.one_apply] at hq'
    rwa [real_inner_comm]
  apply (inv_mul_le_iff₀ hM).mpr
  exact (form_le_trace_mul_inverse hun hsg hpos hsJ hJ v).trans (mul_le_mul_of_nonneg_right ht hq)


theorem OriginalTransport.core_estimates
    (hn : 1 ≤ n) (hk : Model.body K) (hr : K ⊆ closedBall 0 r)
    (hu : Supports (envelope K) u K) (hl : LipschitzOnWith L u K)
    (ht : OriginalTransport K E (slope (envelope K) u 0) T φ H U)
    (hd : TransportDefect K E (slope (envelope K) u 0) φ (dualValue φ) H U
      (fun x => (radius (envelope K) u x)⁻¹) J) :
    let p := slope (envelope K) u 0
    let q := gradient (dualValue φ)
    ∀ᵐ y ∂volume.restrict E, ∀ b : ℝ, ‖q y‖ ≤ b →
      (∀ e, ‖e‖ ≤ 1 → ‖fderiv ℝ T (q y) (U y e) - e‖ ≤
        rootControl (heightScale r) (slopeFactor r b * J (T (q y)))
          (W b ^ 3 * inverseCost (q y) (U y))) ∧
      (∀ M : ℝ, 0 < M → inverseCost (q y) (fderiv ℝ p (T (q y))) ≤ M →
        inverseCost (q y) (U y) ≤ n / M⁻¹ + (slopeFactor r b / M⁻¹) * J (T (q y))) := by
  intro p q
  have hT := ht.inverse_lip_height hn hk hr hu hl
  have hm := (hT.continuous.measurable.comp
    (gradient_measurable (dualValue φ))).aemeasurable (μ := volume.restrict E)
  obtain ⟨_,hp,_,_,hg⟩ := interior_slope_geometry hn hk hu hl
  have hh := ht.forward_hessian.filter_mono ht.ac.ae_le
  have hs := hg.and (hd.nonneg.and (hd.controls.and (ae_of_ae_map hp hh)))
  rw [← ht.inverse_push] at hs
  filter_upwards [ae_of_ae_map hm hs,ht.target_derivatives,ht.target_identity,ht.inverse_hessian]
    with y hy hd' he hU
  intro b hq
  let x := T (q y)
  have hx : x ∈ interior K := ht.inverse_range _
  have heq : p x = q y := ht.inverse_right _
  have heq' : gradient φ (p x) = y := he
  obtain ⟨hG,hj,hdef,hH⟩ := hy
  let G := (fderiv ℝ p x).toLinearMap
  have huG : IsUnit G := by
    have hz : Function.Injective G := by
      intro a b hab
      by_contra hne
      have h := hG.2.1 (a-b) (sub_ne_zero.mpr hne)
      change 0 < inner ℝ (G (a-b)) (a-b) at h
      rw [_root_.map_sub,hab,sub_self,inner_zero_left] at h
      exact (lt_irrefl _) h
    rw [LinearMap.isUnit_iff_ker_eq_bot]
    exact LinearMap.ker_eq_bot.mpr hz
  have hDT : (fderiv ℝ T (p x)).toLinearMap = Ring.inverse G := hd'.1.2.2.2.2.1
  have hdet : LinearMap.det ((H (p x)).toLinearMap * G) = 1 :=
    hd'.1.2.2.2.2.2.2.1
  change InverseExcess G (H (p x)).toLinearMap (U (gradient φ (p x))).toLinearMap
    (radius (envelope K) u x)⁻¹ (J x) at hdef
  rw [heq'] at hdef
  have hinv : ‖LinearMap.toContinuousLinearMap (Ring.inverse G)‖ ≤ (heightScale r : ℝ) := by
    rw [← hDT]
    exact norm_fderiv_le_of_lipschitz ℝ hT
  have hpos (w) : 0 ≤ inner ℝ (U y w) w := by
    rw [real_inner_comm]
    exact hU.2.2.1 w
  obtain ⟨hR,hR'⟩ := original_radius_of_slope hn hk hr hu hl hx
    (show ‖p x‖ ≤ b by rwa [heq])
  have hw : ((radius (envelope K) u x)⁻¹)⁻¹ ≤ slopeFactor r b := by rwa [inv_inv]
  have hσ := hG.2.2.1
  have hπ := hG.2.1
  rw [heq] at hDT
  constructor
  · refine slope_direction_root (w := (radius (envelope K) u x)⁻¹)
      hU.2.2.2.1 hpos hq hj (by unfold slopeFactor; positivity)
      (heightScale r).coe_nonneg hw ?_
    intro v
    have hbd := hdef.moving_metric_of_jacobian hσ hπ hH.2.2.2.1 hH.2.2.1
      hdet (inv_pos.mpr hR) hinv v
    rw [← hDT] at hbd
    exact hbd
  intro M hM htr
  exact hdef.trace_of_chart (P := (Ring.inverse G).toContinuousLinearMap)
    hU.2.2.2.1 hpos (Ring.inverse_mul_cancel G huG) (inv_pos.mpr hR) hj hw (inv_pos.mpr hM)
    (original_lower_form huG hσ hπ hM htr)

end Crossing.Contact
end

/-! A localized integral absorption with a separate budget for
the scalar test. The derivative of the scalar test is free. -/
open Set Filter MeasureTheory Metric LiMath.Analysis
open scoped Topology RealInnerProductSpace NNReal ENNReal ContDiff
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian Crossing.Alex OAI.WeakMTWTransport

variable {n : ℕ} {E V : Set (Model.X n)} {Z : Model.X n → Model.X n}
  {j h : Model.X n → ℝ} {r p k a u d C : ℝ}

def coreRootPrice (r p k a u : ℝ) : ℝ :=
  let t := (1/2) / (k*a+1)
  (4*r+1)/t * p + t*k*u

theorem core_root_price {w f g : ℝ} (hr : 0 ≤ r) (hp : 0 ≤ p) (hk : 0 ≤ k)
    (ha : 0 ≤ a) (hu : 0 ≤ u) (hw : 0 ≤ w) (hg : 0 ≤ g) (hf : |f| ≤ 1)
    (h : f ≠ 0 → g ≤ a + u*w) :
    |f| * rootControl r (p*w) (k*g) ≤ coreRootPrice r p k a u * w + f^2/2 := by
  let t := (1/2) / (k*a+1)
  have ht : 0 < t := by unfold t; positivity
  have ht' : t*(k*a+1) = 1/2 := div_mul_cancel₀ _ (by positivity)
  have h₁ := sq_nonneg (2 * Real.sqrt (r*(p*w)) - t * |f| * Real.sqrt (k*g))
  rw [sub_sq,mul_pow,mul_pow,mul_pow,Real.sq_sqrt (by positivity : 0 ≤ r*(p*w)),
    Real.sq_sqrt (mul_nonneg hk hg),sq_abs] at h₁
  have h₂ := sq_nonneg (Real.sqrt (p*w) - t * |f|)
  rw [sub_sq,mul_pow,Real.sq_sqrt (mul_nonneg hp hw),sq_abs] at h₂
  have hz : f^2*g ≤ f^2*a + u*w := by
    by_cases hz : f = 0
    · simpa [hz] using mul_nonneg hu hw
    have hz' : f^2 ≤ 1 := by nlinarith [sq_abs f, abs_nonneg f]
    linarith only [mul_le_mul_of_nonneg_left (h hz) (sq_nonneg f),
      mul_le_mul_of_nonneg_right hz' (mul_nonneg hu hw)]
  have h₃ : |f| * rootControl r (p*w) (k*g) ≤
      (4*r + 1) / t * (p*w) + t * (f^2*(k*g) + f^2) := by
    rw [rootControl,Real.sqrt_mul (by positivity : 0 ≤ r*(p*w)),div_mul_eq_mul_div,
      ← sub_le_iff_le_add,le_div_iff₀ ht]
    linarith only [h₁,h₂]
  change _ ≤ ((4*r+1)/t*p + t*k*u)*w + f^2/2
  linarith only [h₃,mul_le_mul_of_nonneg_left hz (mul_nonneg ht.le hk),
    congrArg (fun x => x*f^2) ht']

theorem quadraticWeakTest_of_local_root
    (hm : MeasurableSet E) (hz : Measurable Z)
    (hr : 0 ≤ r) (hp : 0 ≤ p) (hk : 0 ≤ k) (ha : 0 ≤ a) (hu : 0 ≤ u)
    (hj : IntegrableOn j E volume) (hpos : ∀ᵐ y ∂volume.restrict E, 0 ≤ j y)
    (hcost : (∫ y in E, j y) ≤ d)
    (hh : ∀ᵐ y ∂volume.restrict E, 0 ≤ h y)
    (htail : ∀ᵐ y ∂volume.restrict E, y ∈ V → h y ≤ a + u*j y)
    (htest : ∀ f : Model.X n → ℝ, ContDiff ℝ 1 f → HasCompactSupport f → tsupport f ⊆ V →
      (∀ y, |f y| ≤ 1) →
      ∀ v w : Model.X n, ‖v‖ ≤ 1 → ‖w‖ ≤ 1 →
      ∃ F : Model.X n → ℝ, IntegrableOn F E volume ∧ |∫ y in E, F y| ≤ C*d ∧
        ∀ᵐ y ∂volume.restrict E, |F y - fderiv ℝ f y v * inner ℝ (Z y) w| ≤
          |f y| * rootControl r (p*j y) (k*h y)) :
    QuadraticWeakTest V (E.indicator Z) ((C + coreRootPrice r p k a u) * d) := by
  intro f hf hc hsv h₁ v w hv hw
  obtain ⟨F,hF,hb,herr⟩ := htest f hf hc hsv h₁ v w hv hw
  let G := fun y => fderiv ℝ f y v * inner ℝ (Z y) w
  have hG : Measurable G :=
    ((hf.continuous_fderiv one_ne_zero).clm_apply continuous_const).measurable.mul
      ((show Continuous (fun z : Model.X n => inner ℝ z w) from
        continuous_id.inner continuous_const).measurable.comp hz)
  let D := coreRootPrice r p k a u
  have hD : 0 ≤ D := by unfold D coreRootPrice; positivity
  have hs : Integrable (fun y => f y^2) volume :=
    (hf.continuous.pow 2).integrable_of_hasCompactSupport (by
      simp_rw [sq]
      exact hc.mul_right)
  have hs' : IntegrableOn (fun y => f y^2) E volume := hs.integrableOn
  have he : ∀ᵐ y ∂volume.restrict E, ‖F y - G y‖ ≤ D*j y + f y ^ 2 / 2 := by
    filter_upwards [herr,hpos,hh,htail] with y hy hj' hh' htail'
    rw [Real.norm_eq_abs]
    exact hy.trans (core_root_price hr hp hk ha hu hj' hh' (h₁ _)
      (fun hfy => htail' (hsv (subset_tsupport f hfy))))
  have hi : IntegrableOn (fun y => D*j y+f y^2/2) E volume :=
    (hj.const_mul D).add (hs'.div_const 2)
  have hd : IntegrableOn (fun y => F y - G y) E volume :=
    hi.mono' (hF.1.sub hG.aestronglyMeasurable) he
  have hgi : IntegrableOn G E volume := by
    simpa only [IntegrableOn,Pi.sub_def,sub_sub_cancel] using hF.sub hd
  have hle := norm_integral_le_of_norm_le hi he
  rw [Real.norm_eq_abs, integral_sub hF hgi,integral_add (hj.const_mul D) (hs'.div_const 2),
    integral_const_mul,integral_div] at hle
  have hle' := hle.trans (add_le_add (mul_le_mul_of_nonneg_left hcost hD)
    (div_le_div_of_nonneg_right (setIntegral_le_integral hs
      (Eventually.of_forall fun _ => sq_nonneg _)) (by norm_num)))
  have hh' := (abs_sub _ _).trans (add_le_add hb hle')
  rw [sub_sub_cancel] at hh'
  have heq : (fun y => fderiv ℝ f y v * inner ℝ (E.indicator Z y) w) = E.indicator G := by
    ext y
    by_cases hy : y ∈ E <;> simp [G,hy]
  rw [heq,integral_indicator hm]
  exact hh'.trans_eq (by unfold D; ring)

end Crossing.Contact
end

/-! Local square oscillation on the actual target. The preliminary
shift may be arbitrarily large. No boundedness of the target and
no global smoothness of the conjugate is used. -/
open Set Filter MeasureTheory Metric LiMath.Analysis
open scoped Topology RealInnerProductSpace NNReal ENNReal ContDiff
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian Crossing.Alex OAI.WeakMTWTransport
variable {n : ℕ} {K E : Set (Model.X n)} {u p T : Model.X n → Model.X n}
  {φ ψ β J : Model.X n → ℝ} {H U : Model.X n → Model.X n →L[ℝ] Model.X n}
  {L B : ℝ≥0} {r b s C A M : ℝ}

variable {t : Model.X n} {d R m a : ℝ} {V : Set (Model.X n)}

def originalCoreCost (n : ℕ) (r b m C M : ℝ) :=
  C*M + coreRootPrice (heightScale r) (slopeFactor r b) (W b ^ 3)
    (n / m⁻¹) (slopeFactor r b / m⁻¹)

theorem OriginalTransport.weak_core
    {χ : Model.X n → ℝ} {G : Model.X n → Model.X n}
    (hn : 1 ≤ n) (hk : Model.body K) (hr : K ⊆ closedBall 0 r)
    (hu : Supports (envelope K) u K) (hl : LipschitzOnWith L u K)
    (ht : OriginalTransport K E (slope (envelope K) u 0) T φ H U)
    (hd : TransportDefect K E (slope (envelope K) u 0) φ (dualValue φ) H U
      (fun x => (radius (envelope K) u x)⁻¹) J)
    (hdef : inverseLoss E (dualValue φ) U + (∫ x in K, J x) = d)
    (he : Model.finitePerimeter E) (hvol : volume E ≠ ⊤)
    (hM : 0 < m)
    (htrace : ∀ᵐ x ∂volume.restrict K, let p := slope (envelope K) u 0; inverseCost (p x) (fderiv ℝ p x) ≤ m)
    (hV : ∀ y ∈ V, ‖y‖ ≤ R)
    (hb : ∀ᵐ y ∂volume.restrict E, y - t ∈ V → ‖gradient (dualValue φ) y‖ ≤ b)
    (hC : SlopeControl n (heightScale r) a s C) (hc : SlopeCut χ a s)
    (hflat : ∀ z, ‖z‖ ≤ b → χ z = 1 ∧ fderiv ℝ χ z = 0 ∧ ‖z‖ ≤ a)
    (hG : CoreClamp G (r+R) M) :
    let X := T ∘ gradient (dualValue φ)
    QuadraticWeakTest V (((fun y => y+t) ⁻¹' E).indicator (fun y => y-X (y+t)))
      (originalCoreCost n r b m C M * d) := by
  intro X
  let p := slope (envelope K) u 0
  let q := gradient (dualValue φ)
  let j := fun y => J (X y)
  let h := fun y => inverseCost (q y) (U y)
  let Ω := (fun y => y-t) ⁻¹' V
  let D := fun y => X y - y
  have hT := ht.inverse_lip_height hn hk hr hu hl
  have hX : Measurable X := hT.continuous.measurable.comp (gradient_measurable _)
  obtain ⟨hj,hj₀,hj'⟩ := ht.pull_integrable hd.integrable hd.nonneg
  have hcost : (∫ y in E, j y) ≤ d :=
    hj'.trans_le ((le_add_of_nonneg_left hd.inverse_nonneg).trans_eq hdef)
  have hslack : inverseLoss E (dualValue φ) U ≤ d :=
    (le_add_of_nonneg_right (integral_nonneg_of_ae hd.nonneg)).trans_eq hdef
  have hh : ∀ᵐ y ∂volume.restrict E, 0 ≤ h y := by
    filter_upwards [ht.inverse_hessian] with y hy
    exact inverse_cost_positive hy.2.2.2.1 (fun w => by rw [real_inner_comm]; exact hy.2.2.1 w)
  have hp := ht.core_estimates hn hk hr hu hl hd
  have htail : ∀ᵐ y ∂volume.restrict E, y ∈ Ω →
      h y ≤ (n:ℝ) / m⁻¹ + (slopeFactor r b / m⁻¹) * j y := by
    rw [← ht.inverse_push] at htrace
    filter_upwards [hp,hb,ae_of_ae_map hX.aemeasurable htrace] with y hy hy' htr
    intro hw
    apply (hy b (hy' hw)).2 m hM
    change inverseCost (p (X y)) (fderiv ℝ p (X y)) ≤ m at htr
    rwa [show p (X y) = q y from ht.inverse_right _] at htr
  have hW : QuadraticWeakTest Ω (E.indicator (fun y => D y+t))
      (originalCoreCost n r b m C M * d) := by
    refine quadraticWeakTest_of_local_root he.1
      ((hX.sub measurable_id).add_const t) (heightScale r).coe_nonneg
      (show 0 ≤ slopeFactor r b by unfold slopeFactor; positivity)
      (pow_nonneg (W_pos b).le 3) (by positivity)
      (by unfold slopeFactor; positivity) hj hj₀ hcost hh htail ?_
    intro f hf hfc hfs hf1 v w hv hw
    obtain ⟨hP,hP₀,hP₁,A,hP₂⟩ := hG.probe_bounds hf hfc hf1 t hv hw
    have hpa := ht.toZeroScalePair.passage hn he hvol ht.ac
    have hac : (volume.restrict E).map (gradient (dualValue φ)) ≪ volume := by
      rw [ht.backward]
      exact ht.ac
    obtain ⟨hI,hF⟩ := hpa.localized hac hT hC hc hP hP₀ hP₁ hP₂
    have hm : 0 ≤ M := (norm_nonneg _).trans (hG.val 0)
    refine ⟨_,hI,hF.trans (mul_le_mul_of_nonneg_left hslack (mul_nonneg hC.pos.le hm)),?_⟩
    filter_upwards [hp,hb] with y hy hy'
    have hb' (hs : y ∈ tsupport f) := hy' (hfs hs)
    apply hG.probe_error hf hv hw
    · intro hs
      exact ⟨(hflat _ (hb' hs)).1,(hflat _ (hb' hs)).2.1⟩
    · intro hs
      change ‖X y - y + t‖ ≤ r + R
      rw [show X y - y + t = X y - (y-t) by abel]
      exact (norm_sub_le _ _).trans (add_le_add
        (mem_closedBall_zero_iff.mp (hr (interior_subset (ht.inverse_range _)))) (hV _ (hfs hs)))
    · exact fun hs => (hy b (hb' hs)).1
  have heq : (fun y => y+t) ⁻¹' Ω = V := by
    ext y
    simp [Ω]
  have hW' := hW.align_inverse (X := X) (fun y => by unfold D; abel)
  rwa [heq] at hW'

end Crossing.Contact
end
