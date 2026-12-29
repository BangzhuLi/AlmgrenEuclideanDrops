module

public import Frontier.Orientation
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.Analysis.Calculus.FDeriv.Congr
public import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
public import Mathlib.Analysis.Calculus.TangentCone.Real
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.MeasureTheory.Measure.OpenPos

@[expose] public section

/-! R22 §5, lines 302–316. The transport instance is in Frontier.Transport. -/
open Set MeasureTheory MeasureTheory.Measure Filter
open scoped ENNReal
noncomputable section
namespace Crossing.Jacobian
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [μ.IsAddHaarMeasure]
    {K S E : Set X} {Y p q : X → X} {M G U : X → X →L[ℝ] X}

omit [μ.IsAddHaarMeasure] in
/-- An injective map preserving restricted volume preserves the volume
of each of its measurable subimages. Measurability of the image is proved,
not included in the hypotheses. -/
theorem volume_image (hS : MeasurableSet S) (hY : MapsTo Y S E)
    (hi : InjOn Y S) (hd : ∀ x ∈ S, HasFDerivWithinAt Y (M x) S x)
    (hp : (μ.restrict S).map Y = μ.restrict E)
    {A : Set X} (hA : MeasurableSet A) (hAS : A ⊆ S) :
    μ (Y '' A) = μ A := by
  have hm : MeasurableSet (Y '' A) :=
    measurable_image_of_fderivWithin (f' := M) hA
      (fun x hx => (hd x (hAS hx)).mono hAS) (hi.mono hAS)
  have hy : AEMeasurable Y (μ.restrict S) :=
    ContinuousOn.aemeasurable (fun x hx => (hd x hx).continuousWithinAt) hS
  have hsub : Y '' A ⊆ E := by
    rintro _ ⟨x, hx, rfl⟩
    exact hY (hAS hx)
  have he : (Y ⁻¹' (Y '' A)) ∩ S = A := by
    ext x
    constructor
    · rintro ⟨⟨z, hz, hzx⟩, hx⟩
      exact hi (hAS hz) hx hzx ▸ hz
    · exact fun hx => ⟨⟨x, hx, rfl⟩, hAS hx⟩
  calc
    μ (Y '' A) = μ.restrict E (Y '' A) := by
      rw [Measure.restrict_apply hm, inter_eq_self_of_subset_left hsub]
    _ = (μ.restrict S).map Y (Y '' A) := by rw [hp]
    _ = μ A := by rw [Measure.map_apply_of_aemeasurable hy hm,
      Measure.restrict_apply' hS, he]

/-- The absolute determinant is determined by the pushforward, without
orientation or an assumed Jacobian density formula. -/
theorem abs_det_one (hS : MeasurableSet S) (hY : MapsTo Y S E)
    (hi : InjOn Y S) (hd : ∀ x ∈ S, HasFDerivWithinAt Y (M x) S x)
    (hp : (μ.restrict S).map Y = μ.restrict E) :
    ∀ᵐ x ∂μ.restrict S, |(M x).det| = 1 := by
  have hJ : (fun x => ENNReal.ofReal |(M x).det|) =ᵐ[μ.restrict S] (fun _ => 1) := by
    refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite₀
      (aemeasurable_ofReal_abs_det_fderivWithin μ hS hd) aemeasurable_const ?_
    intro A hA _
    rw [setLIntegral_one, Measure.restrict_apply hA, Measure.restrict_restrict hA]
    have hs : A ∩ S ⊆ S := inter_subset_right
    exact (lintegral_abs_det_fderiv_eq_addHaar_image μ (hA.inter hS)
      (f' := M) (fun x hx => (hd x hx.2).mono hs) (hi.mono hs)).trans
        (volume_image hS hY hi hd hp (hA.inter hS) hs)
  filter_upwards [hJ] with x hx
  exact ENNReal.ofReal_eq_one.mp hx

omit [FiniteDimensional ℝ X] [BorelSpace X] in
/-- A full subset of a convex body has the same closure. No extension
of Y off the good set is involved. -/
theorem body_subset_closure (hK : Convex ℝ K) (hI : (interior K).Nonempty)
    (hfull : ∀ᵐ x ∂μ.restrict K, x ∈ S) : K ⊆ closure S := by
  have hnull : μ (interior K ∩ (closure S)ᶜ) = 0 := by
    have h := ae_imp_of_ae_restrict hfull
    rw [ae_iff] at h
    refine measure_mono_null ?_ h
    intro x hx
    exact fun hx' => hx.2 (subset_closure (hx' (interior_subset hx.1)))
  have hemp := (isOpen_interior.inter isClosed_closure.isOpen_compl).eq_empty_of_measure_zero hnull
  have hsub : interior K ⊆ closure S := by
    intro x hx
    by_contra h
    have hx' : x ∈ interior K ∩ (closure S)ᶜ := ⟨hx, h⟩
    rw [hemp] at hx'
    exact hx'
  have h := closure_minimal hsub isClosed_closure
  rw [hK.closure_interior_eq_closure_of_nonempty_interior hI] at h
  exact subset_closure.trans h

/-- Both identities on K, from relative derivatives on one common Borel
set. No assumption of global differentiability or global injectivity of Y.
The orientation hypothesis is only nonnegativity, not a magnitude bound. -/
theorem paired_identities (hK : Convex ℝ K) (hI : (interior K).Nonempty)
    (hS : MeasurableSet S) (hsK : S ⊆ K) (hfull : S =ᵐ[μ] K)
    (hY : MapsTo Y S E) (hi : InjOn p K) (hinv : EqOn (q ∘ Y) p S)
    (hp : (μ.restrict K).map Y = μ.restrict E)
    (hd : ∀ x ∈ S, HasFDerivWithinAt Y (M x) S x)
    (hq : ∀ y ∈ Y '' S, HasFDerivWithinAt q (U y) (Y '' S) y)
    (hg : ∀ x ∈ S, HasFDerivWithinAt p (G x) S x)
    (hor : ∀ᵐ x ∂μ.restrict K, 0 ≤ (M x).det) :
    ∀ᵐ x ∂μ.restrict K, (M x).det = 1 ∧ (U (Y x)).comp (M x) = G x := by
  have heq : μ.restrict S = μ.restrict K := Measure.restrict_congr_set hfull
  have hmem : ∀ᵐ x ∂μ.restrict K, x ∈ S := by
    rw [← heq]
    exact ae_restrict_mem hS
  have hiY : InjOn Y S := by
    intro x hx y hy hxy
    exact hi (hsK hx) (hsK hy) ((hinv hx).symm.trans ((congrArg q hxy).trans (hinv hy)))
  have hvol := abs_det_one (μ := μ) hS hY hiY hd (by rw [heq, hp])
  rw [heq] at hvol
  have hcl := body_subset_closure hK hI hmem
  filter_upwards [hmem, hvol, hor] with x hx hv ho
  rw [abs_of_nonneg ho] at hv
  refine ⟨hv, ?_⟩
  have hu : UniqueDiffWithinAt ℝ S x :=
    (uniqueDiffWithinAt_convex hK hI (subset_closure (hsK hx))).mono_closure hcl
  have hchain := (hq (Y x) ⟨x, hx, rfl⟩).comp x (hd x hx) (fun z hz => ⟨z, hz, rfl⟩)
  exact hu.eq hchain ((hg x hx).congr hinv (hinv hx))

/-- In the factored case the sign input disappears. The pairing B is the
Riesz pairing in the application. -/
theorem factored_identities (H : X → X →L[ℝ] X) (B : X → X →ₗ[ℝ] ℝ)
    (hK : Convex ℝ K) (hI : (interior K).Nonempty)
    (hS : MeasurableSet S) (hsK : S ⊆ K) (hfull : S =ᵐ[μ] K)
    (hY : MapsTo Y S E) (hi : InjOn p K) (hinv : EqOn (q ∘ Y) p S)
    (hp : (μ.restrict K).map Y = μ.restrict E)
    (hd : ∀ x ∈ S, HasFDerivWithinAt Y ((H (p x)).comp (G x)) S x)
    (hq : ∀ y ∈ Y '' S, HasFDerivWithinAt q (U y) (Y '' S) y)
    (hg : ∀ x ∈ S, HasFDerivWithinAt p (G x) S x)
    (hpos : ∀ x ∈ S, ∀ v : X, v ≠ 0 → 0 < B (G x v) v)
    (hsemi : ∀ x ∈ S, ∀ v : X, 0 ≤ B v (H (p x) v)) :
    ∀ᵐ x ∂μ.restrict K, ((H (p x)).comp (G x)).det = 1 ∧
      (U (Y x)).comp ((H (p x)).comp (G x)) = G x := by
  refine paired_identities (M := fun x => (H (p x)).comp (G x))
    hK hI hS hsK hfull hY hi hinv hp hd hq hg ?_
  rw [← Measure.restrict_congr_set hfull]
  filter_upwards [ae_restrict_mem hS] with x hx
  apply det_nonneg_of_dual_test
  intro v hv
  exact ⟨B (G x v), hpos x hx v hv, hsemi x hx (G x v)⟩

end Crossing.Jacobian

