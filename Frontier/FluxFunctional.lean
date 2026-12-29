module

public import Frontier.InwardMap
public import Frontier.InwardFlux
public import Frontier.SmoothGauss
public import Frontier.TraceRepresentation

@[expose] public section

open Set Filter MeasureTheory
open scoped Topology CompactlySupported
noncomputable section
namespace Crossing.Contact
open LiMath.Analysis

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [μ.IsAddHaarMeasure]
  {K : Set X} {N W V : X → X}

/-- Sign of the first variation for a strictly outward vector field. -/
theorem outward_flux (hk : IsCompact K) (hc : Convex ℝ K)
    (hw : ContDiff ℝ 1 W) (h : ∀ y v, Outer K y v → 0 < inner ℝ v (W y)) :
    0 ≤ ∫ x in K, traceDiv W x ∂μ := by
  have hi : ∀ y v, Outer K y v → inner ℝ v ((-W) y) < 0 := by
    intro y v hv
    rw [Pi.neg_apply,inner_neg_right,neg_lt_zero]
    exact h y v hv
  have he := inward_flux (μ := μ) hk hw.neg (inward_mapsTo hk hc hw.neg.continuous hi)
  have hf : traceDiv (-W) = fun x => - traceDiv W x := by
    funext x
    unfold traceDiv
    rw [fderiv_neg, ContinuousLinearMap.toLinearMap_neg, map_neg]
  change (∫ x in K, traceDiv (-W) x ∂μ) ≤ 0 at he
  rwa [hf,integral_neg,neg_nonpos] at he

private def smoothFields (X : Type*) [NormedAddCommGroup X] [InnerProductSpace ℝ X] :
    Submodule ℝ (X → X) where
  carrier := {W | ContDiff ℝ 1 W}
  zero_mem' := (show ContDiff ℝ 1 (fun _ : X => (0:X)) from contDiff_const)
  add_mem' := fun {W _V} hw hv => (show ContDiff ℝ 1 W from hw).add hv
  smul_mem' := fun r W hw => (show ContDiff ℝ 1 W from hw).const_smul r

private theorem flux_integrable (hk : IsCompact K) (hw : ContDiff ℝ 1 W) :
    IntegrableOn (traceDiv W) K μ := by
  let L : (X →L[ℝ] X) →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    ((LinearMap.trace ℝ X).comp LinearMap.toContinuousLinearMap.symm.toLinearMap)
  exact (L.continuous.comp (hw.continuous_fderiv one_ne_zero)).continuousOn.integrableOn_compact hk

private def totalFlux (μ : Measure X) [μ.IsAddHaarMeasure] (hk : IsCompact K) :
    smoothFields X →ₗ[ℝ] ℝ where
  toFun W := ∫ x in K, traceDiv W.val x ∂μ
  map_add' := by
    intro W V
    have hw : ContDiff ℝ 1 W.val := W.property
    have hv : ContDiff ℝ 1 V.val := V.property
    have ha : traceDiv (W+V).val = fun x => traceDiv W.val x + traceDiv V.val x := by
      funext x
      change traceDiv (W.val + V.val) x = _
      unfold traceDiv
      rw [fderiv_add (hw.differentiable one_ne_zero x) (hv.differentiable one_ne_zero x),
        ContinuousLinearMap.toLinearMap_add,map_add]
    rw [ha,integral_add (flux_integrable hk hw) (flux_integrable hk hv)]
  map_smul' := by
    intro r W
    have hw : ContDiff ℝ 1 W.val := W.property
    have ha : traceDiv (r • W).val = fun x => r • traceDiv W.val x := by
      funext x
      change traceDiv (r • W.val) x = _
      unfold traceDiv
      rw [fderiv_const_smul (hw.differentiable one_ne_zero x),
        ContinuousLinearMap.toLinearMap_smul, map_smul]
    rw [ha,integral_smul]
    rfl

private def normalTrace (s : Set X) [CompactSpace s] (hn : Continuous N) :
    smoothFields X →ₗ[ℝ] C_c(s,ℝ) where
  toFun W :=
    ⟨⟨fun x => inner ℝ (N x) (W.val x),
       (hn.inner (show ContDiff ℝ 1 W.val from W.property).continuous).comp continuous_subtype_val⟩,
      HasCompactSupport.of_compactSpace _⟩
  map_add' := by
    intro W V
    ext x
    exact inner_add_right _ _ _
  map_smul' := by
    intro r W
    ext x
    exact real_inner_smul_right _ _ _

/-- A positive boundary measure is constructed from the sign of the inward
variation. The boundary measure and perimeter are not part of the input. -/
theorem boundary_measure (μ : Measure X) [μ.IsAddHaarMeasure]
    (hk : IsCompact K) (hc : Convex ℝ K) (hi : (interior K).Nonempty)
    (hN : ContDiff ℝ 1 N) (ho : ∀ y v, Outer K y v → N y = v) :
    ∃ σ : Measure X, IsFiniteMeasure σ ∧ σ (skin K)ᶜ = 0 ∧
      ∀ W : X → X, ContDiff ℝ 1 W →
        (∫ x in K, traceDiv W x ∂μ) = ∫ y in skin K, inner ℝ (N y) (W y) ∂σ := by
  have hs : IsCompact (skin K) := by
    rw [skin_eq_frontier hk.isClosed hc hi]
    exact hk.of_isClosed_subset isClosed_frontier hk.isClosed.frontier_subset
  let : CompactSpace (skin K) := isCompact_iff_compactSpace.mp hs
  let T := normalTrace (skin K) hN.continuous
  let J := totalFlux μ hk
  have unit : ∃ u, ∀ x, T u x = 1 := by
    refine ⟨⟨N,hN⟩,fun x => ?_⟩
    obtain ⟨v,hv⟩ := x.property
    change inner ℝ (N x) (N x) = 1
    rw [ho _ _ hv,real_inner_self_eq_norm_sq,hv.2.1,one_pow]
  have pos (W) (h : ∀ x, 0 < T W x) : 0 ≤ J W := by
    refine outward_flux hk hc (show ContDiff ℝ 1 W.val from W.property) ?_
    intro y v hv
    rw [← ho _ _ hv]
    exact h ⟨y, v, hv⟩
  obtain ⟨ν,hν,he⟩ := trace_representation T J unit pos
  let i : skin K → X := Subtype.val
  have hm : MeasurableEmbedding i := MeasurableEmbedding.subtype_coe hs.measurableSet
  refine ⟨ν.map i,Measure.isFiniteMeasure_map ν i,?_,fun W hW => ?_⟩
  · rw [Measure.map_apply hm.measurable hs.measurableSet.compl]
    have hem : i ⁻¹' (skin K)ᶜ = ∅ := eq_empty_of_forall_notMem fun x hx => hx x.property
    rw [hem,measure_empty]
  · have hpre : i ⁻¹' skin K = univ := eq_univ_of_forall fun x => x.property
    rw [hm.setIntegral_map,hpre,setIntegral_univ]
    exact he ⟨W,hW⟩

theorem smooth_gauss_of_normal (μ : Measure X) [μ.IsAddHaarMeasure]
    (hk : IsCompact K) (hc : Convex ℝ K) (hi : (interior K).Nonempty)
    (hN : ContDiff ℝ 1 N) (ho : ∀ y v, Outer K y v → N y = v) :
    ∃ σ : Measure X, IsFiniteMeasure σ ∧ σ (skin K)ᶜ = 0 ∧ SmoothGaussLaw K N μ σ := by
  obtain ⟨σ,hf,hs,he⟩ := boundary_measure μ hk hc hi hN ho
  exact ⟨σ,hf,hs,fun W hW => he W (hW.of_le (by decide))⟩

end Crossing.Contact
end
