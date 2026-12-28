import Frontier.SlopeCutoff
import Frontier.FrameSquares
import Frontier.OriginalPassage
import Frontier.SmoothInverse

/-! A localized field for the original inverse passage. Only its
slope derivative enters the loss coefficient, so test functions
in the second variable need no prescribed derivative bound. -/
open Set Filter MeasureTheory Metric LiMath.Analysis
open scoped Topology RealInnerProductSpace NNReal ENNReal ContDiff
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian Crossing.Alex OAI.WeakMTWTransport
open Crossing.MetricOT
variable {n : ℕ} {E : Set (Model.X n)} {T : Model.X n → Model.X n}
  {χ ψ : Model.X n → ℝ} {P : Model.X n × Model.X n → Model.X n}
  {U : Model.X n → Model.X n →L[ℝ] Model.X n}
  {B : ℝ≥0} {b s C A M : ℝ}

def localizedInverse (χ : Model.X n → ℝ) (T : Model.X n → Model.X n)
    (P : Model.X n × Model.X n → Model.X n) (a : Model.X n × Model.X n) :=
  χ a.1 • P (T a.1,a.2)

theorem localizedInverse_deriv (hc : ContDiff ℝ 1 χ)
    (ht : ContDiff ℝ 1 T) (hp : ContDiff ℝ 1 P)
    (a e : Model.X n × Model.X n) :
    fderiv ℝ (localizedInverse χ T P) a e =
      χ a.1 • fderiv ℝ P (T a.1,a.2) (fderiv ℝ T a.1 e.1,e.2) +
      fderiv ℝ χ a.1 e.1 • P (T a.1,a.2) := by
  have hx : HasFDerivAt Prod.fst (ContinuousLinearMap.fst ℝ _ _) a := hasFDerivAt_fst
  have hy : HasFDerivAt Prod.snd (ContinuousLinearMap.snd ℝ _ _) a := hasFDerivAt_snd
  have h₁ := (hc.differentiable one_ne_zero a.1).hasFDerivAt.comp a hx
  have h₂ := (ht.differentiable one_ne_zero a.1).hasFDerivAt.comp a hx
  have h₃ := (hp.differentiable one_ne_zero (T a.1,a.2)).hasFDerivAt.comp a
    (f := fun z : Model.X n × Model.X n => (T z.1,z.2)) (h₂.prodMk hy)
  have h := (h₁.smul h₃).fderiv
  change fderiv ℝ (localizedInverse χ T P) a = _ at h
  rw [h]
  rfl

theorem localizedInverse_flux (hc : ContDiff ℝ 1 χ)
    (ht : ContDiff ℝ 1 T) (hp : ContDiff ℝ 1 P) (z y : Model.X n)
    (Q : Model.X n →L[ℝ] Model.X n) :
    fluxTrace (localizedInverse χ T P) z y Q =
      slopeDiv χ P y z (T z) (fderiv ℝ T z) Q := by
  unfold fluxTrace
  rw [← sum_form_trace (EuclideanSpace.basisFun (Fin n) ℝ)]
  unfold slopeDiv
  refine Finset.sum_congr rfl ?_
  intro i _
  let e := EuclideanSpace.basisFun (Fin n) ℝ i
  change inner ℝ (fderiv ℝ (localizedInverse χ T P) (z,y) (Q e,e)) e = _
  rw [localizedInverse_deriv hc ht hp]
  rfl

theorem localizedInverse_joint (hc : SlopeCut χ b s) (ht : ContDiff ℝ 1 T)
    (ht' : LipschitzWith B T) (hP : ContDiff ℝ 1 P) (hp : ∀ a, ‖P a‖ ≤ M)
    (hp' : ∀ a, ‖fderiv ℝ P a‖ ≤ A) (a : Model.X n × Model.X n) :
    ‖fderiv ℝ (localizedInverse χ T P) a‖ ≤ A * ((B:ℝ)+1) + s * M := by
  have hm := (norm_nonneg _).trans (hp a)
  have ha := (norm_nonneg _).trans (hp' a)
  have hs := (norm_nonneg _).trans (hc.deriv a.1)
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro e
  rw [localizedInverse_deriv hc.smooth ht hP]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_eq_abs]
  have hx : ‖e.1‖ ≤ ‖e‖ := by rw [Prod.norm_def]; exact le_max_left _ _
  have hy : ‖e.2‖ ≤ ‖e‖ := by rw [Prod.norm_def]; exact le_max_right _ _
  have hu : ‖(fderiv ℝ T a.1 e.1,e.2)‖ ≤ ((B:ℝ)+1) * ‖e‖ := by
    rw [Prod.norm_def,add_mul,one_mul]
    exact max_le (((fderiv ℝ T a.1).le_opNorm _).trans
      ((mul_le_mul (norm_fderiv_le_of_lipschitz ℝ ht') hx (norm_nonneg _) (by positivity)).trans
        (le_add_of_nonneg_right (norm_nonneg _))))
      (hy.trans (le_add_of_nonneg_left (by positivity)))
  refine (add_le_add ((mul_le_of_le_one_left (norm_nonneg _) (hc.val _)).trans
    (((fderiv ℝ P _).le_opNorm _).trans (mul_le_mul (hp' _) hu (norm_nonneg _) ha)))
    (mul_le_mul (((fderiv ℝ χ _).le_opNorm _).trans
      (mul_le_mul (hc.deriv _) hx (norm_nonneg _) hs)) (hp _) (norm_nonneg _)
      (by positivity))).trans_eq ?_
  ring

theorem SlopeControl.localized_trace (ht : ContDiff ℝ 1 T)
    (hT : LipschitzWith B T) (hC : SlopeControl n B b s C)
    (hc : SlopeCut χ b s) (hP : ContDiff ℝ 1 P) (hp : ∀ a, ‖P a‖ ≤ M)
    (hp' : ∀ a v, ‖fderiv ℝ P a (v,0)‖ ≤ M * ‖v‖)
    (z y : Model.X n) (Q : Model.X n →L[ℝ] Model.X n)
    (hs : Q.toLinearMap.IsSymmetric) (hu : ∀ v, 0 ≤ inner ℝ (Q v) v) :
    |slopeTrace (localizedInverse χ T P) z y Q| ≤ C*M*inverseCost z Q := by
  have hm := (norm_nonneg _).trans (hp (T z,y))
  have hs' := (norm_nonneg _).trans (hc.deriv z)
  have hw := (W_pos b).le
  have hq := inverse_cost_positive hs hu (q := z)
  have hbound (e : Model.X n) (he : ‖e‖ ≤ 1) :
      |inner ℝ (fderiv ℝ (localizedInverse χ T P) (z,y) (Q e,0)) e| ≤
        ((B:ℝ)+s) * W b ^ 3 * M * inverseCost z Q := by
    rw [localizedInverse_deriv hc.smooth ht hP]
    by_cases hz : ‖z‖ ≤ b
    · have h' := slope_hessian_bound hs hu he hz
      apply (abs_real_inner_le_norm _ _).trans
      apply (mul_le_of_le_one_right (norm_nonneg _) he).trans
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul,norm_smul,Real.norm_eq_abs]
      have hD := ((fderiv ℝ T z).le_opNorm (Q e)).trans
        (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hT) (norm_nonneg _))
      have hχ := ((fderiv ℝ χ z).le_opNorm (Q e)).trans
        (mul_le_mul_of_nonneg_right (hc.deriv z) (norm_nonneg _))
      refine (add_le_add ((mul_le_of_le_one_left (norm_nonneg _) (hc.val z)).trans
        ((hp' (T z,y) _).trans (mul_le_mul_of_nonneg_left hD hm)))
        (mul_le_mul hχ (hp (T z,y)) (norm_nonneg _) (by positivity))).trans ?_
      calc
        _ = ((B:ℝ)+s) * M * ‖Q e‖ := by ring
        _ ≤ ((B:ℝ)+s) * M * (W b ^ 3 * inverseCost z Q) :=
          mul_le_mul_of_nonneg_left h' (by positivity)
        _ = _ := by ring
    · obtain ⟨h₀,h₁⟩ := hc.supp z (lt_of_not_ge hz)
      simp only [h₀,h₁,zero_apply,zero_smul,add_zero,inner_zero_left,abs_zero]
      positivity
  let e := EuclideanSpace.basisFun (Fin n) ℝ
  unfold slopeTrace
  rw [← sum_form_trace e]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    hbound (e i) (e.norm_eq_one i).le)).trans ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC.cost hm) hq)
  exact le_of_eq (by ring)

end Crossing.Contact
end

/-! Passage for a Lipschitz slope inverse and bounded localized
tests, with arbitrary finite-perimeter targets via InversePassage. -/
open Set Filter MeasureTheory Metric LiMath.Analysis
open scoped Topology RealInnerProductSpace NNReal ENNReal ContDiff
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian Crossing.Alex OAI.WeakMTWTransport
variable {n : ℕ} {E : Set (Model.X n)} {T : Model.X n → Model.X n}
  {χ ψ : Model.X n → ℝ} {P : Model.X n × Model.X n → Model.X n}
  {U : Model.X n → Model.X n →L[ℝ] Model.X n}
  {B : ℝ≥0} {b s C A M : ℝ}

theorem InversePassage.localized (hi : InversePassage E ψ U)
    (ha : (volume.restrict E).map (gradient ψ) ≪ volume)
    (ht : LipschitzWith B T) (hC : SlopeControl n B b s C)
    (hc : SlopeCut χ b s) (hP : ContDiff ℝ 1 P) (hp : ∀ a, ‖P a‖ ≤ M)
    (h₁ : ∀ a v, ‖fderiv ℝ P a (v,0)‖ ≤ M * ‖v‖)
    (h₂ : ∀ a, ‖fderiv ℝ P a‖ ≤ A) :
    let f := fun y => slopeDiv χ P y (gradient ψ y) (T (gradient ψ y))
      (fderiv ℝ T (gradient ψ y)) (U y)
    IntegrableOn f E ∧ |∫ y in E, f y| ≤ C * M * inverseLoss E ψ U := by
  intro f
  have hm : 0 ≤ M := (norm_nonneg _).trans (hp 0)
  obtain ⟨Y,hY⟩ := exists_lip_smoothing ht
  let F := fun i => localizedInverse χ (Y i) P
  have hF (i : ℕ) : ContDiff ℝ 1 (F i) :=
    (hc.smooth.comp contDiff_fst).smul
      (hP.comp (((hY.C1 i).comp contDiff_fst).prodMk contDiff_snd))
  have hval (i : ℕ) (t) : ‖F i t‖ ≤ M := by
    unfold F localizedInverse
    rw [norm_smul,Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hc.val _)).trans (hp _)
  have hlim : ∀ᵐ y ∂volume.restrict E, Tendsto
      (fun j => fluxTrace (F j) (gradient ψ y) y (U y)) atTop (𝓝 (f y)) := by
    have hd : ∀ᵐ z ∂(volume.restrict E).map (gradient ψ), DifferentiableAt ℝ T z :=
      (ht.ae_differentiableAt (μ := volume)).filter_mono ha.ae_le
    filter_upwards [ae_of_ae_map (gradient_measurable _).aemeasurable hd] with y hy
    unfold F
    simp_rw [localizedInverse_flux hc.smooth (hY.C1 _) hP]
    exact slopeDiv_tendsto hc.smooth hP tendsto_const_nhds (hY.pointwise _)
      (hY.deriv _ hy) tendsto_const_nhds
  refine (hi F f (A * ((B:ℝ)+1) + s*M) M (C*M) hF hval
    (fun i => localizedInverse_joint hc (hY.C1 i) (hY.lip i) hP hp h₂)
    (fun i => hC.localized_trace (hY.C1 i) (hY.lip i) hc hP hp h₁) hlim).2 ?_
  intro i z y
  by_cases hz : ‖z‖ ≤ b
  · exact (hval i (z,y)).trans (by
      rw [mul_right_comm C]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (hC.margin _ hz) hm)
  unfold F localizedInverse
  rw [(hc.supp _ (lt_of_not_ge hz)).1,zero_smul,norm_zero]
  exact mul_nonneg (mul_nonneg hC.pos.le hm) (sub_nonneg.mpr (norm_normal_lt_one _).le)

end Crossing.Contact
end

/-! A bounded extension of the displacement-coordinate test.
The cost of its slope derivative is independent of the derivative
of the scalar test and of the preliminary translation. -/
open Set Filter MeasureTheory Metric LiMath.Analysis
open scoped Topology RealInnerProductSpace NNReal ENNReal ContDiff
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian Crossing.Alex OAI.WeakMTWTransport
open Crossing.MetricOT
variable {n : ℕ} {V : Set (Model.X n)} {χ f : Model.X n → ℝ}
  {G : Model.X n → Model.X n} {M b r s : ℝ}
  {x y z v w t : Model.X n} {Q D : Model.X n →L[ℝ] Model.X n}

structure CoreClamp (G : Model.X n → Model.X n) (r M : ℝ) : Prop where
  smooth : ContDiff ℝ 1 G
  val : ∀ z, ‖G z‖ ≤ M
  deriv : ∀ z, ‖fderiv ℝ G z‖ ≤ M
  flat : ∀ z, ‖z‖ ≤ r → G z = z ∧ fderiv ℝ G z = ContinuousLinearMap.id ℝ _

theorem exists_core_clamp (n : ℕ) (r : ℝ) :
    ∃ (G : Model.X n → Model.X n) (M : ℝ), CoreClamp G r M := by
  let b : ContDiffBump (0 : Model.X n) := ⟨|r|+1,|r|+2,by positivity,by linarith⟩
  let G := fun z : Model.X n => b z • z
  have hG : ContDiff ℝ 1 G := b.contDiff.smul contDiff_id
  have hc : HasCompactSupport G := b.hasCompactSupport.smul_right
  obtain ⟨m,hm⟩ := hc.exists_bound_of_continuous hG.continuous
  obtain ⟨a,ha⟩ := (hc.fderiv ℝ).exists_bound_of_continuous
    (hG.continuous_fderiv one_ne_zero)
  refine ⟨G,max m a,hG,fun z => (hm z).trans (le_max_left _ _),
    fun z => (ha z).trans (le_max_right _ _),?_⟩
  intro z hz
  have ht : ‖z‖ < |r|+1 := lt_of_le_of_lt (hz.trans (le_abs_self _)) (lt_add_one _)
  have hh := b.eventuallyEq_one_of_mem_ball (x := z)
    (by rw [mem_ball,dist_zero_right]; exact ht)
  have he : G =ᶠ[𝓝 z] id := by
    filter_upwards [hh] with a ha'
    simp only [G,ha',Pi.one_apply,one_smul,id_eq]
  exact ⟨he.eq_of_nhds,by rw [he.fderiv_eq,fderiv_id]⟩

def coreCoefficient (G : Model.X n → Model.X n) (f : Model.X n → ℝ)
    (t w : Model.X n) (a : Model.X n × Model.X n) :=
  f a.2 * inner ℝ w (G (a.1-a.2+t))

def coreProbe (G : Model.X n → Model.X n) (f : Model.X n → ℝ)
    (t v w : Model.X n) (a : Model.X n × Model.X n) :=
  coreCoefficient G f t w a • v

theorem CoreClamp.coefficient_C1 (h : CoreClamp G r M)
    (hf : ContDiff ℝ 1 f) (t w : Model.X n) :
    ContDiff ℝ 1 (coreCoefficient G f t w) :=
  (hf.comp contDiff_snd).mul (contDiff_const.inner ℝ
    (h.smooth.comp ((contDiff_fst.sub contDiff_snd).add contDiff_const)))

theorem CoreClamp.coefficient_deriv (h : CoreClamp G r M) (hf : ContDiff ℝ 1 f)
    (t w : Model.X n) (a e : Model.X n × Model.X n) :
    fderiv ℝ (coreCoefficient G f t w) a e =
      f a.2 * inner ℝ w (fderiv ℝ G (a.1-a.2+t) (e.1-e.2)) +
      inner ℝ w (G (a.1-a.2+t)) * fderiv ℝ f a.2 e.2 := by
  have hx : HasFDerivAt Prod.fst (ContinuousLinearMap.fst ℝ _ _) a := hasFDerivAt_fst
  have hy : HasFDerivAt Prod.snd (ContinuousLinearMap.snd ℝ _ _) a := hasFDerivAt_snd
  have ha := (hf.differentiable one_ne_zero a.2).hasFDerivAt.comp a hy
  have hb := (h.smooth.differentiable one_ne_zero (a.1-a.2+t)).hasFDerivAt.comp a
    (f := fun u => u.1-u.2+t) ((hx.sub hy).add_const t)
  have hd := (innerSL ℝ w).hasFDerivAt.comp a hb
  have he := (ha.mul hd).fderiv
  change fderiv ℝ (coreCoefficient G f t w) a = _ at he
  rw [he]
  rfl

theorem CoreClamp.probe_deriv (h : CoreClamp G r M) (hf : ContDiff ℝ 1 f)
    (t v w : Model.X n) (a e : Model.X n × Model.X n) :
    fderiv ℝ (coreProbe G f t v w) a e =
      fderiv ℝ (coreCoefficient G f t w) a e • v :=
  congrArg (fun l : Model.X n × Model.X n →L[ℝ] Model.X n => l e)
    (((h.coefficient_C1 hf t w).differentiable one_ne_zero a).hasFDerivAt.smul_const v).fderiv

theorem CoreClamp.probe_bounds (h : CoreClamp G r M) (hf : ContDiff ℝ 1 f)
    (hc : HasCompactSupport f) (h₁ : ∀ z, |f z| ≤ 1) (t : Model.X n)
    (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
    let P := coreProbe G f t v w
    ContDiff ℝ 1 P ∧ (∀ a, ‖P a‖ ≤ M) ∧
    (∀ a x, ‖fderiv ℝ P a (x,0)‖ ≤ M * ‖x‖) ∧
    ∃ A, ∀ a, ‖fderiv ℝ P a‖ ≤ A := by
  intro P
  have hm : 0 ≤ M := (norm_nonneg _).trans (h.val 0)
  have hw' (u) : |inner ℝ w u| ≤ ‖u‖ :=
    (abs_real_inner_le_norm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hw)
  have hv' (u : ℝ) : ‖u • v‖ ≤ |u| := by
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) hv
  refine ⟨(h.coefficient_C1 hf t w).smul contDiff_const,?_,?_,?_⟩
  · intro a
    apply (hv' (coreCoefficient G f t w a)).trans
    rw [coreCoefficient,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (h₁ _)).trans ((hw' _).trans (h.val _))
  · intro a x
    unfold P
    rw [h.probe_deriv hf, h.coefficient_deriv hf]
    simp only [sub_zero,map_zero,mul_zero,add_zero]
    refine (hv' _).trans ?_
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (h₁ _)).trans
      ((hw' _).trans (((fderiv ℝ G _).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (h.deriv _) (norm_nonneg _))))
  obtain ⟨A,hA⟩ := (hc.fderiv ℝ).exists_bound_of_continuous
    (hf.continuous_fderiv one_ne_zero)
  have ha : 0 ≤ A := (norm_nonneg _).trans (hA 0)
  refine ⟨2*M+M*A, fun a => ContinuousLinearMap.opNorm_le_bound _ (by positivity) ?_⟩
  intro e
  have hx : ‖e.1‖ ≤ ‖e‖ := by rw [Prod.norm_def]; exact le_max_left _ _
  have hy : ‖e.2‖ ≤ ‖e‖ := by rw [Prod.norm_def]; exact le_max_right _ _
  have hz := (norm_sub_le e.1 e.2).trans (add_le_add hx hy)
  unfold P
  rw [h.probe_deriv hf,h.coefficient_deriv hf]
  refine (hv' _).trans ((abs_add_le _ _).trans ?_)
  rw [abs_mul,abs_mul,← Real.norm_eq_abs (fderiv ℝ f a.2 e.2)]
  refine (add_le_add ((mul_le_of_le_one_left (abs_nonneg _) (h₁ _)).trans
    ((hw' _).trans (((fderiv ℝ G _).le_opNorm _).trans
      (mul_le_mul (h.deriv _) hz (norm_nonneg _) hm))))
    (mul_le_mul ((hw' _).trans (h.val _))
      (((fderiv ℝ f _).le_opNorm _).trans (mul_le_mul (hA _) hy (norm_nonneg _) ha))
        (norm_nonneg _) hm)).trans_eq ?_
  ring

end Crossing.Contact
end

/-! The exact regular density of the inverse displacement test. -/
open Set Filter MeasureTheory Metric LiMath.Analysis
open scoped Topology RealInnerProductSpace NNReal ENNReal ContDiff
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian Crossing.Alex OAI.WeakMTWTransport
open Crossing.MetricOT
variable {n : ℕ} {V : Set (Model.X n)} {χ f : Model.X n → ℝ}
  {G : Model.X n → Model.X n} {M b r s : ℝ}
  {x y z v w t : Model.X n} {Q D : Model.X n →L[ℝ] Model.X n}

theorem CoreClamp.probe_formula (h : CoreClamp G r M) (hf : ContDiff ℝ 1 f)
    (D Q : Model.X n →L[ℝ] Model.X n) (t v w : Model.X n)
    (hc : y ∈ tsupport f → χ z = 1 ∧ fderiv ℝ χ z = 0)
    (hr : y ∈ tsupport f → ‖x-y+t‖ ≤ r) :
    slopeDiv χ (coreProbe G f t v w) y z x D Q =
      fderiv ℝ f y v * inner ℝ (x-y+t) w + f y * inner ℝ (D (Q v) - v) w := by
  by_cases hy : y ∈ tsupport f
  · obtain ⟨h₁,h₂⟩ := hc hy
    obtain ⟨h₃,h₄⟩ := h.flat _ (hr hy)
    let a := (fderiv ℝ (coreCoefficient G f t w) (x,y)).comp
      ((D.comp Q).prod (ContinuousLinearMap.id ℝ _))
    let L := a.toLinearMap.smulRight v
    have he (e : Model.X n) : slopeAction χ (coreProbe G f t v w) y z x D Q e = L e := by
      rw [slopeAction,h₁,h₂,zero_apply,zero_smul,add_zero,one_smul,h.probe_deriv hf]
      rfl
    unfold slopeDiv
    simp_rw [he]
    rw [sum_form_trace]
    unfold L
    rw [LinearMap.trace_smulRight]
    change fderiv ℝ (coreCoefficient G f t w) (x,y) (D (Q v),v) = _
    rw [h.coefficient_deriv hf]
    simp only [h₃,h₄,ContinuousLinearMap.id_apply]
    rw [real_inner_comm w,real_inner_comm w]
    ring
  have hf₀ : f y = 0 := by
    by_contra he
    exact hy (subset_tsupport f he)
  have hd := fderiv_of_notMem_tsupport ℝ hy
  simp [slopeDiv,slopeAction,h.probe_deriv hf,h.coefficient_deriv hf,coreProbe,
    coreCoefficient,hf₀,hd]

theorem CoreClamp.probe_error (h : CoreClamp G r M)
    (hf : ContDiff ℝ 1 f) (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1)
    (hc : y ∈ tsupport f → χ z = 1 ∧ fderiv ℝ χ z = 0)
    (hr : y ∈ tsupport f → ‖x-y+t‖ ≤ r)
    {A : ℝ} (hA : y ∈ tsupport f → ∀ e, ‖e‖ ≤ 1 → ‖D (Q e) - e‖ ≤ A) :
    |slopeDiv χ (coreProbe G f t v w) y z x D Q -
      fderiv ℝ f y v * inner ℝ (x-y+t) w| ≤ |f y| * A := by
  rw [h.probe_formula hf D Q t v w hc hr,add_sub_cancel_left,abs_mul]
  by_cases hy : y ∈ tsupport f
  · exact mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) hw).trans (hA hy v hv))) (abs_nonneg _)
  have hf₀ : f y = 0 := by
    by_contra he
    exact hy (subset_tsupport f he)
  rw [hf₀,abs_zero,zero_mul,zero_mul]

end Crossing.Contact
end
