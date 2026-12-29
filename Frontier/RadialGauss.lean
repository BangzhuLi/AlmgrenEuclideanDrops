module

public import Frontier.FluxFunctional
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section

/-! A first-order Gauss formula when the true outward unit normal is
only continuous on the supporting boundary. The positive trace of the
radial field replaces any smooth extension of the normal. -/
open Set Filter MeasureTheory
open scoped Topology CompactlySupported ENNReal
noncomputable section
namespace Crossing.Contact
open LiMath.Analysis

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
  {K : Set X} {N W : X → X}

/- The C¹ domain and volume functional parallel the private definitions
in FluxFunctional. Only the restricted trace is used here. -/
private def radialFields (X : Type*) [NormedAddCommGroup X] [InnerProductSpace ℝ X] :
    Submodule ℝ (X → X) where
  carrier := {W | ContDiff ℝ 1 W}
  zero_mem' := (show ContDiff ℝ 1 (fun _ : X => (0:X)) from contDiff_const)
  add_mem' := fun {W _} hw hv => (show ContDiff ℝ 1 W from hw).add hv
  smul_mem' := fun r W hw => (show ContDiff ℝ 1 W from hw).const_smul r

private theorem radial_integrable {μ : Measure X} [μ.IsAddHaarMeasure]
    (hk : IsCompact K) (hw : ContDiff ℝ 1 W) : IntegrableOn (traceDiv W) K μ := by
  let L : (X →L[ℝ] X) →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    ((LinearMap.trace ℝ X).comp LinearMap.toContinuousLinearMap.symm.toLinearMap)
  exact (L.continuous.comp (hw.continuous_fderiv one_ne_zero)).continuousOn.integrableOn_compact hk

private def radialFlux (μ : Measure X) [μ.IsAddHaarMeasure] (hk : IsCompact K) :
    radialFields X →ₗ[ℝ] ℝ where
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
    rw [ha,integral_add (radial_integrable hk hw) (radial_integrable hk hv)]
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

/-- A strictly positive trace suffices. Normalize inside C_c, apply
trace_representation, then absorb the reciprocal into a finite measure. -/
theorem trace_representation_of_positive {S D : Type*}
    [TopologicalSpace S] [T2Space S] [CompactSpace S]
    [MeasurableSpace S] [BorelSpace S] [AddCommGroup D] [Module ℝ D]
    (T : D →ₗ[ℝ] C_c(S,ℝ)) (J : D →ₗ[ℝ] ℝ)
    (unit : ∃ u, ∀ x, 0 < T u x)
    (pos : ∀ v, (∀ x, 0 < T v x) → 0 ≤ J v) :
    ∃ σ : Measure S, IsFiniteMeasure σ ∧ ∀ v, J v = ∫ x, T v x ∂σ := by
  obtain ⟨u,hu⟩ := unit
  let q : S → ℝ := fun x => (T u x)⁻¹
  have hq (x : S) : 0 < q x := inv_pos.mpr (hu x)
  have hc : Continuous q := (T u).continuous.inv₀ (fun x => (hu x).ne')
  let U : D →ₗ[ℝ] C_c(S,ℝ) :=
    { toFun := fun v => ⟨⟨fun x => q x * T v x, hc.mul (T v).continuous⟩,
        HasCompactSupport.of_compactSpace _⟩
      map_add' := by
        intro a b
        ext x
        change q x * T (a+b) x = q x * T a x + q x * T b x
        rw [map_add,CompactlySupportedContinuousMap.add_apply,mul_add]
      map_smul' := by
        intro c v
        ext x
        change q x * T (c • v) x = c * (q x * T v x)
        rw [map_smul,CompactlySupportedContinuousMap.smul_apply,smul_eq_mul,mul_left_comm] }
  have hunit (x : S) : U u x = 1 := inv_mul_cancel₀ (hu x).ne'
  have hpos (v : D) (h : ∀ x, 0 < U v x) : 0 ≤ J v :=
    pos v (fun x => pos_of_mul_pos_right (show 0 < q x * T v x from h x) (hq x).le)
  obtain ⟨ν,hν,hJ⟩ := trace_representation U J ⟨u,hunit⟩ hpos
  have hi : Integrable q ν := hc.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  refine ⟨ν.withDensity (fun x => ENNReal.ofReal (q x)),
    isFiniteMeasure_withDensity_ofReal hi.hasFiniteIntegral,fun v => ?_⟩
  rw [hJ,integral_withDensity_eq_integral_toReal_smul hc.measurable.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (Eventually.of_forall fun x => by
    change q x * T v x = (ENNReal.ofReal (q x)).toReal • T v x
    rw [ENNReal.toReal_ofReal (hq x).le,smul_eq_mul])

private def radialTrace (s : Set X) [CompactSpace s] (hn : ContinuousOn N s) :
    radialFields X →ₗ[ℝ] C_c(s,ℝ) where
  toFun W :=
    ⟨⟨fun x => inner ℝ (N x) (W.val x),
       hn.domRestrict.inner ((show ContDiff ℝ 1 W.val from W.property).continuous.comp
         continuous_subtype_val)⟩, HasCompactSupport.of_compactSpace _⟩
  map_add' := by
    intro W V
    ext x
    exact inner_add_right _ _ _
  map_smul' := by
    intro r W
    ext x
    exact real_inner_smul_right _ _ _

omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] in
/-- Every interior point determines a strictly outward radial field. -/
theorem radial_trace_pos {x c v : X} (hi : c ∈ interior K) (ho : Outer K x v) :
    0 < inner ℝ v (x-c) := by
  obtain ⟨s,hs,hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hi)
  have hb : c + (s/2) • v ∈ K := by
    apply hball
    rw [Metric.mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,
      ho.2.1,mul_one,abs_of_pos (half_pos hs)]
    exact half_lt_self hs
  have hl := ho.2.2 _ hb
  rw [inner_sub_right,inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,
    ho.2.1] at hl
  rw [inner_sub_right]
  linarith only [hl,hs]

/-- The unweighted Gauss measure on the supporting boundary. N is not
differentiated and needs no continuity beyond the boundary. -/
theorem boundary_measure_of_continuousOn (μ : Measure X) [μ.IsAddHaarMeasure]
    (hk : IsCompact K) (hc : Convex ℝ K) (hi : (interior K).Nonempty)
    (hN : ContinuousOn N (skin K)) (ho : ∀ y v, Outer K y v → N y = v) :
    ∃ σ : Measure X, IsFiniteMeasure σ ∧ σ (skin K)ᶜ = 0 ∧
      ∀ W : X → X, ContDiff ℝ 1 W →
        (∫ x in K, traceDiv W x ∂μ) = ∫ y in skin K, inner ℝ (N y) (W y) ∂σ := by
  have hs : IsCompact (skin K) := by
    rw [skin_eq_frontier hk.isClosed hc hi]
    exact hk.of_isClosed_subset isClosed_frontier hk.isClosed.frontier_subset
  let : CompactSpace (skin K) := isCompact_iff_compactSpace.mp hs
  let T := radialTrace (skin K) hN
  let J := radialFlux μ hk
  have unit : ∃ u, ∀ x, 0 < T u x := by
    obtain ⟨c,hc'⟩ := hi
    have hd : ContDiff ℝ 1 (fun x : X => x - c) := contDiff_id.sub contDiff_const
    refine ⟨⟨_,hd⟩,fun x => ?_⟩
    obtain ⟨v,hv⟩ := x.property
    change 0 < inner ℝ (N x) (x.val - c)
    rw [ho _ _ hv]
    exact radial_trace_pos hc' hv
  have pos (W) (h : ∀ x, 0 < T W x) : 0 ≤ J W := by
    refine outward_flux hk hc (show ContDiff ℝ 1 W.val from W.property) ?_
    intro y v hv
    rw [← ho _ _ hv]
    exact h ⟨y,v,hv⟩
  obtain ⟨ν,hν,he⟩ := trace_representation_of_positive T J unit pos
  let i : skin K → X := Subtype.val
  have hm : MeasurableEmbedding i := MeasurableEmbedding.subtype_coe hs.measurableSet
  refine ⟨ν.map i,Measure.isFiniteMeasure_map ν i,?_,fun W hW => ?_⟩
  · rw [Measure.map_apply hm.measurable hs.measurableSet.compl]
    have hem : i ⁻¹' (skin K)ᶜ = ∅ := eq_empty_of_forall_notMem fun x hx => hx x.property
    rw [hem,measure_empty]
  · have hpre : i ⁻¹' skin K = univ := eq_univ_of_forall fun x => x.property
    rw [hm.setIntegral_map,hpre,setIntegral_univ]
    exact he ⟨W,hW⟩

/-- The same measure realizes smooth and Lipschitz flux without any
extension of the normal away from the skin. -/
theorem gauss_of_continuous_normal (μ : Measure X) [μ.IsAddHaarMeasure]
    (hk : IsCompact K) (hc : Convex ℝ K) (hi : (interior K).Nonempty)
    (hN : ContinuousOn N (skin K)) (ho : ∀ y v, Outer K y v → N y = v) :
    ∃ σ : Measure X, IsFiniteMeasure σ ∧ σ (skin K)ᶜ = 0 ∧
      SmoothGaussLaw K N μ σ ∧ GaussLaw K N μ σ := by
  obtain ⟨σ,hf,hs,he⟩ := boundary_measure_of_continuousOn μ hk hc hi hN ho
  have hg : SmoothGaussLaw K N μ σ := fun W hW => he W (hW.of_le (by decide))
  exact ⟨σ,hf,hs,hg,gauss_of_smooth_on hk hc hi hN (measure_lt_top _ _) hg⟩

end Crossing.Contact
end
