module

public import Frontier.LayerIntegral
public import Frontier.LayerAmbient
public import Frontier.LayerConvergence

@[expose] public section

/-! Difference of integrals against a field agreeing with the signed
normal in the collar. Only the symmetric difference needs the identity. -/
open Set Filter MeasureTheory Metric LiMath.Analysis
open scoped Topology ContDiff NNReal ENNReal
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K : Set (Model.X n)} {p q u x y : Model.X n} {r t a b : ℝ}
variable {D : Set (Model.X n)} {d ψ f : Model.X n → ℝ} {W V : Model.X n → Model.X n}

open scoped Pointwise
variable {A B : Set (Model.X n)}

theorem layer_difference {g : Model.X n → ℝ} (hd : MeasurableSet A)
    (he : MeasurableSet B) (ha : A ⊆ D) (hb : B ⊆ D)
    (hf : IntegrableOn f D volume) (hg : IntegrableOn g D volume)
    (h : ∀ᵐ x ∂volume.restrict D, x ∈ symmDiff A B → f x = g x) :
    (∫ x in A, f x) - (∫ x in B, f x) = (∫ x in A, g x) - ∫ x in B, g x := by
  have H : (fun x => A.indicator f x - B.indicator f x) =ᵐ[volume.restrict D]
      (fun x => A.indicator g x - B.indicator g x) := by
    filter_upwards [h] with x hx
    by_cases hA : x ∈ A
    · by_cases hB : x ∈ B
      · simp [hA,hB]
      · simp [hA,hB,hx (Or.inl ⟨hA,hB⟩)]
    · by_cases hB : x ∈ B
      · simp [hA,hB,hx (Or.inr ⟨hB,hA⟩)]
      · simp [hA,hB]
  have hr := integral_congr_ae H
  rw [integral_sub (hf.indicator hd) (hf.indicator he),
      integral_sub (hg.indicator hd) (hg.indicator he),
      setIntegral_indicator hd,setIntegral_indicator hd,
      setIntegral_indicator he,setIntegral_indicator he,
      inter_eq_right.mpr ha,inter_eq_right.mpr hb] at hr
  exact hr

theorem layer_field (hn : 1 ≤ n) (hk : Model.body K) (hr : 0 < r)
    (hs : InnerSpheres K r) (hf : LocallyLipschitz f) :
    ∃ W : Model.X n → Model.X n, LocallyLipschitz W ∧
      ∀ x, -(r/2) < signedSupport K x →
        inner ℝ (gradient (signedSupport K) x) (W x) = f x := by
  obtain ⟨_,hm,hl⟩ := signed_collar hn hk hr hs
  have hlip : LipschitzOnWith (Real.toNNReal (2/r)) (gradient (signedSupport K))
      {x | -(r/2) < signedSupport K x} := by
    rw [lipschitzOnWith_iff_norm_sub_le,Real.coe_toNNReal _ (by positivity)]
    exact hl
  obtain ⟨U,hU,he⟩ := hlip.extend_finite_dimension
  refine ⟨_,layer_smul hf hU.locallyLipschitz,?_⟩
  intro x hx
  rw [← he (show x ∈ {x | -(r/2) < signedSupport K x} from hx),
    real_inner_smul_right,real_inner_self_eq_norm_sq,(hm x hx).1,one_pow,mul_one]

theorem layer_collar_trace (hn : 1 ≤ n) (hk : Model.body K) (hr : 0 < r)
    (hs : InnerSpheres K r) (he : ∀ x, -(r/2) < signedSupport K x →
        inner ℝ (gradient (signedSupport K) x) (W x) = f x)
    (hx : -(r/2) < signedSupport K x) (hw : DifferentiableAt ℝ W x) :
    traceDiv (fun y => signedSupport K y • W y) x -
      signedSupport K x * traceDiv W x = f x := by
  have ho : IsOpen {x | -(r/2) < signedSupport K x} :=
    isOpen_lt continuous_const (continuous_signedSupport hn hk)
  have hd := ((signed_collar hn hk hr hs).1.differentiableOn
    (by decide) x hx).differentiableAt (ho.mem_nhds hx)
  rw [layer_trace_product hd hw,add_sub_cancel_left,
    hd.hasGradientAt.hasFDerivAt.fderiv]
  exact he x hx

theorem layer_collar_difference (hn : 1 ≤ n) (hk : Model.body K) (hr : 0 < r)
    (hs : InnerSpheres K r) (hD : Model.body D) (hsub : K ⊆ D)
    {σ : Measure (Model.X n)} (hg : GaussLaw D V volume σ)
    (hf : Continuous f) (hw : LocallyLipschitz W)
    (he : ∀ x, -(r/2) < signedSupport K x →
        inner ℝ (gradient (signedSupport K) x) (W x) = f x)
    (ha : MeasurableSet A) (ha' : A ⊆ D)
    (hnear : ∀ x ∈ symmDiff A K, -(r/2) < signedSupport K x) :
    let d := signedSupport K
    let F := traceDiv (fun y => d y • W y)
    (∫ x in A, f x) - (∫ x in K, f x) =
      ((∫ x in A, F x) - ∫ x in K, F x) -
        ((∫ x in A, d x * traceDiv W x) - ∫ x in K, d x * traceDiv W x) := by
  intro d F
  have hi : IntegrableOn F D volume :=
    layer_integrable hD hg (layer_smul (signedSupport_lipschitz hn hk).locallyLipschitz hw)
  have hm : IntegrableOn (fun x => d x * traceDiv W x) D volume :=
    (layer_integrable hD hg hw).continuousOn_mul (continuous_signedSupport hn hk).continuousOn hD.1
  have h := layer_difference ha hk.1.measurableSet ha' hsub
    (hf.continuousOn.integrableOn_compact hD.1) (hi.sub hm) (by
      filter_upwards [layer_diff hw hD] with x hx
      intro hx'
      exact (layer_collar_trace hn hk hr hs he (hnear x hx') hx).symm)
  erw [integral_sub (hi.mono_set ha') (hm.mono_set ha'),
    integral_sub (hi.mono_set hsub) (hm.mono_set hsub)] at h
  rw [h]
  ring

end Crossing.Contact
end
