module

public import Frontier.WeakInverse
public import Frontier.SlabDerivative

@[expose] public section

/-! Bounds for arbitrary local scalar tests of the inverse displacement. -/

open Set Filter MeasureTheory MeasureTheory.Measure Metric LiMath.Analysis
open scoped Topology NNReal ENNReal
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian Crossing.Alex

variable {n : ℕ} {K E : Set (Model.X n)} {p T : Model.X n → Model.X n}
    {φ Φ ψ β J f : Model.X n → ℝ} {H U : Model.X n → Model.X n →L[ℝ] Model.X n}
    {B C R : ℝ≥0} {Y : ℕ → Model.X n → Model.X n} {v w : Model.X n} {M L : ℝ}

variable {a : Model.X n} {s c d Q : ℝ} {D : Set (Model.X n)}

/-- An abstract local variation bound controls the full directional pairing
on the target. The target may have empty interior. -/
theorem boundary_directional_pairing {Z : Model.X n → Model.X n}
    (hc : 0 < c) (hM : 0 < M) (hQ : 0 < Q)
    (hb : ∀ X, Model.test X D → c * (∫ y in E, traceDiv X y) ≤ d)
    (hf : ContDiff ℝ 1 f) (hk : HasCompactSupport f) (hs : tsupport f ⊆ D)
    (hm : ∀ y, |f y| ≤ M) (hz : ContDiff ℝ 1 Z)
    (hZ : ∀ y ∈ D, ‖Z y‖ ≤ Q) (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
    IntegrableOn (fun y => fderiv ℝ f y v * inner ℝ (Z y) w) E ∧
    IntegrableOn (fun y => f y * inner ℝ (fderiv ℝ Z y v) w) E ∧
    |(∫ y in E, fderiv ℝ f y v * inner ℝ (Z y) w) +
      (∫ y in E, f y * inner ℝ (fderiv ℝ Z y v) w)| ≤ (M*Q) * (d/c) := by
  let g y := inner ℝ (Z y) w
  let A y := f y * g y
  have hg : ContDiff ℝ 1 g := hz.inner ℝ contDiff_const
  have ha : ContDiff ℝ 1 A := hf.mul hg
  have hcs : HasCompactSupport A := hk.mul_right
  have h0 : tsupport A ⊆ D := by
    apply Subset.trans _ hs
    apply closure_mono
    exact fun y hy h => hy (by simp [A,h])
  have hp : 0 < M*Q := mul_pos hM hQ
  have hA (y) : |A y| ≤ M*Q := by
    by_cases h : y ∈ D
    · rw [show A y = _ from rfl,abs_mul]
      exact mul_le_mul (hm y) ((abs_real_inner_le_norm _ _).trans
        ((mul_le_of_le_one_right (norm_nonneg _) hw).trans (hZ y h))) (abs_nonneg _) hM.le
    · rw [image_eq_zero_of_notMem_tsupport (fun hx => h (h0 hx)),abs_zero]
      exact hp.le
  have ht (u : Model.X n) (hu : ‖u‖ ≤ 1) :
      (∫ y in E, fderiv ℝ A y u) ≤ M*Q*(d/c) := by
    let X (y) := ((M*Q)⁻¹ * A y) • u
    have hx : Model.test X D := by
      refine ⟨(contDiff_const.mul ha).smul contDiff_const,?_,?_,?_⟩
      · exact (hcs.mul_left).smul_right
      · apply Subset.trans _ h0
        apply closure_mono
        exact fun y hy h => hy (by simp [X,h])
      · intro y
        rw [show X y = _ from rfl,norm_smul,Real.norm_eq_abs,abs_mul,abs_of_pos (inv_pos.mpr hp)]
        exact (mul_le_of_le_one_right (by positivity) hu).trans
          ((inv_mul_le_iff₀ hp).mpr (by simpa using hA y))
    have he (y) : traceDiv X y = (M*Q)⁻¹ * fderiv ℝ A y u := by
      let H := ((M*Q)⁻¹ : ℝ)
      have he' := ((ha.differentiable one_ne_zero y).hasFDerivAt.const_mul H).smul_const u
      unfold X traceDiv
      rw [he'.fderiv]
      exact LinearMap.trace_smulRight (H • fderiv ℝ A y).toLinearMap u
    have h := hb X hx
    simp only [he,integral_const_mul] at h
    exact (inv_mul_le_iff₀ hp).mp ((le_div_iff₀' hc).mpr h)
  obtain ⟨hi,hj,_⟩ := comp_directional_by_parts (E := univ) hf hk (by simp)
    contDiff_id hz v w
  simp only [id_eq,fderiv_id,ContinuousLinearMap.id_apply,IntegrableOn,restrict_univ] at hi hj
  have heq (y) : fderiv ℝ A y v =
      fderiv ℝ f y v * inner ℝ (Z y) w + f y * inner ℝ (fderiv ℝ Z y v) w := by
    have hgd : fderiv ℝ g y v = inner ℝ (fderiv ℝ Z y v) w := by
      have hh := (innerSL ℝ w).hasFDerivAt.comp y
        (hz.differentiable one_ne_zero y).hasFDerivAt
      rw [show g = (innerSL ℝ w) ∘ Z from funext fun t => real_inner_comm _ _,hh.fderiv]
      exact real_inner_comm (fderiv ℝ Z y v) w
    have hmul := fderiv_mul (hf.differentiable one_ne_zero y)
      (hg.differentiable one_ne_zero y)
    rw [show A = f * g from rfl,hmul,_root_.add_apply,
      _root_.smul_apply,_root_.smul_apply,hgd,smul_eq_mul,smul_eq_mul,
      mul_comm (g y),add_comm]
  refine ⟨hj.integrableOn,hi.integrableOn,?_⟩
  rw [← integral_add hj.integrableOn hi.integrableOn]
  simp only [← heq]
  have hn := ht (-v) (by simpa using hv)
  simp only [map_neg,integral_neg] at hn
  exact abs_le.mpr ⟨neg_le.mp hn,ht v hv⟩

/-- The smoothed directional integrals need not converge as a sequence.
Extract a scalar subsequence, then charge its possible loss to the same
inverse deficit using the signed Fatou estimate. -/
theorem inner_boundary_test_defect (he : Bornology.IsBounded E) (hp : Model.finitePerimeter E)
    {u : ℕ → Model.X n → ℝ} (hs : GradientSequence ψ C u)
    (hu : ∀ᵐ y ∂volume, HessianAt ψ (U y) y)
    (hf : ContDiff ℝ 1 f) (hk : HasCompactSupport f) (ha : tsupport f ⊆ D)
    (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1)
    (hM : 0 < M) (hm : ∀ y, |f y| ≤ M)
    (hb : ∀ i, ∀ y ∈ D, ‖gradient (u i) y‖ ≤ L)
    (hT : ContDiff ℝ 1 T) (ht : LipschitzWith B T)
    (hc : 0 < c) (hQ : 0 < Q) (hZ : ∀ z, ‖z‖ ≤ L → ‖T z‖ ≤ Q)
    (hcut : ∀ X, Model.test X D → c * (∫ y in E, traceDiv X y) ≤ inverseLoss E ψ U) :
    |(∫ y in E, fderiv ℝ f y v * inner ℝ (T (gradient ψ y)) w) +
      (∫ y in E, f y * inner ℝ (fderiv ℝ T (gradient ψ y) (U y v)) w)| ≤
      M * Q * (inverseLoss E ψ U / c) + M * (B : ℝ) * W L ^ 3 * inverseLoss E ψ U := by
  let X (i : ℕ) (y : Model.X n) := fderiv ℝ f y v * inner ℝ (T (gradient (u i) y)) w
  let Z (i : ℕ) (y : Model.X n) :=
    f y * inner ℝ (fderiv ℝ T (gradient (u i) y) (fderiv ℝ (gradient (u i)) y v)) w
  let A := M * Q * (inverseLoss E ψ U / c)
  let b i := (∫ y in E, X i y) + (∫ y in E, Z i y)
  have hi (i : ℕ) : IntegrableOn (Z i) E ∧ |b i| ≤ A := by
    have hq := smooth_gradient_C1 (hs.1 i).1
    have h := boundary_directional_pairing hc hM hQ hcut hf hk ha hm
      (hT.comp hq) (fun y hy => hZ _ (hb i y hy)) hv hw
    have hd y : fderiv ℝ (T ∘ gradient (u i)) y =
        (fderiv ℝ T (gradient (u i) y)).comp (fderiv ℝ (gradient (u i)) y) :=
      fderiv_comp _ (hT.differentiable one_ne_zero _) (hq.differentiable one_ne_zero _)
    simp only [hd,ContinuousLinearMap.comp_apply,Function.comp_apply] at h
    exact h.2
  obtain ⟨t,htb,k,hk',hl⟩ := isCompact_Icc.tendsto_subseq
    (x := b) (fun i => show b i ∈ Icc (-A) A from abs_le.mp (hi i).2)
  have lim := directional_test_limit (E := E) (Y := fun i y => T (gradient (u i) y))
    (T := fun y => T (gradient ψ y)) hf hk v w
    (fun i => ht.continuous.measurable.comp (gradient_measurable (u i)))
    (fun i y => lip_bound_at_zero ht (gradient_norm_le_lip (hs.1 i).2.2 y))
    ((ae_restrict_of_ae hu).mono (fun y hy => (ht.continuous.tendsto _).comp (hs.2 y (U y) hy).1))
  let J₀ := ∫ y in E, fderiv ℝ f y v * inner ℝ (T (gradient ψ y)) w
  have hl' : Tendsto (fun i => ∫ y in E, Z (k i) y) atTop (𝓝 (t - J₀)) := by
    refine (hl.sub (lim.2.comp hk'.tendsto_atTop)).congr' (Eventually.of_forall fun i => ?_)
    change b (k i) - (∫ y in E, X (k i) y) = _
    exact add_sub_cancel_left _ _
  have hs' : GradientSequence ψ C (u ∘ k) :=
    ⟨fun i => hs.1 (k i),fun y A h =>
      ⟨(hs.2 y A h).1.comp hk'.tendsto_atTop, (hs.2 y A h).2.comp hk'.tendsto_atTop⟩⟩
  have h := (localized_signed_defect (T := fderiv ℝ T) (B := L) he hp hs' hu hv hw hM.le B.2 hm
    (fun i y hy => hb (k i) y (ha (subset_tsupport f hy)))
    (hT.continuous_fderiv one_ne_zero) (fun _ => norm_fderiv_le_of_lipschitz ℝ ht)
    (fun i => (hi (k i)).1) hl').2
  change |J₀ + _| ≤ A + _
  rw [sub_sub] at h
  have htabs : |t| ≤ A := abs_le.mpr htb
  have hh := (abs_sub t _).trans (add_le_add htabs h)
  rw [sub_sub_cancel] at hh
  exact hh

end Crossing.Contact
end
