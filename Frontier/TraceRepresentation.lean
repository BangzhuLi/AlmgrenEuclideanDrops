module

public import Mathlib.Analysis.Convex.Cone.Extension
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

@[expose] public section
open Set Filter MeasureTheory
open scoped Topology CompactlySupported
noncomputable section
namespace Crossing.Contact
open CompactlySupportedContinuousMap
variable {S D : Type*} [TopologicalSpace S] [T2Space S] [CompactSpace S]
  [MeasurableSpace S] [BorelSpace S] [AddCommGroup D] [Module ℝ D]

/-- Positivity on strictly positive traces gives a measure representation.
The range only has to contain the constant one and need not be dense. -/
theorem trace_representation (T : D →ₗ[ℝ] C_c(S,ℝ)) (J : D →ₗ[ℝ] ℝ)
    (unit : ∃ u, ∀ x, T u x = 1)
    (pos : ∀ v, (∀ x, 0 < T v x) → 0 ≤ J v) :
    ∃ σ : Measure S, IsFiniteMeasure σ ∧ ∀ v, J v = ∫ x, T v x ∂σ := by
  obtain ⟨u,hu⟩ := unit
  have nn (v : D) (hv : ∀ x, 0 ≤ T v x) : 0 ≤ J v := by
    have h : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), 0 ≤ J v + t * J u := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht' : 0 < t := ht
      rw [← smul_eq_mul,← map_smul,← map_add]
      apply pos
      intro x
      rw [map_add,map_smul,CompactlySupportedContinuousMap.add_apply,CompactlySupportedContinuousMap.smul_apply,hu,smul_eq_mul,mul_one]
      exact add_pos_of_nonneg_of_pos (hv x) ht'
    have hlim : Tendsto (fun t : ℝ => J v + t * J u) (𝓝[>] 0) (𝓝 (J v)) := by
      simpa only [zero_mul,add_zero] using
        (tendsto_const_nhds (x := J v) |>.add
          ((show Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds).mul
            (tendsto_const_nhds (x := J u))))
    exact ge_of_tendsto hlim h
  have mono (v w : D) (h : T v = T w) : J v ≤ J w := by
    rw [← sub_nonneg,← map_sub]
    apply nn
    intro x
    simp [h]
  have fac (v w : D) (h : T v = T w) : J v = J w :=
    le_antisymm (mono _ _ h) (mono _ _ h.symm)
  choose R hr using fun y : T.range => (show ∃ v, T v = y.val from y.property)
  let L : T.range →ₗ[ℝ] ℝ :=
    { toFun := fun y => J (R y)
      map_add' := by
        intro y z
        rw [← map_add]
        apply fac
        rw [hr,map_add,hr,hr]
        rfl
      map_smul' := by
        intro c y
        change J _ = c • J _
        rw [← map_smul]
        apply fac
        rw [hr,map_smul,hr]
        rfl }
  let f : C_c(S,ℝ) →ₗ.[ℝ] ℝ := ⟨T.range,L⟩
  let P : PointedCone ℝ C_c(S,ℝ) :=
    { carrier := {x | 0 ≤ x}
      zero_mem' := (show (0 : C_c(S,ℝ)) ≤ 0 from le_rfl)
      add_mem' := fun {x y} hx hy => (show 0 ≤ x + y from add_nonneg hx hy)
      smul_mem' := by
        intro r y hy x
        change 0 ≤ (r : ℝ) * y x
        exact mul_nonneg r.2 (hy x) }
  have hf (y : f.domain) (hy : (y : C_c(S,ℝ)) ∈ P) : 0 ≤ f y := by
    apply nn (R y)
    intro x
    rw [hr]
    exact (show 0 ≤ (y : C_c(S,ℝ)) from hy) x
  have hco (y : C_c(S,ℝ)) : ∃ x : f.domain, (x : C_c(S,ℝ)) + y ∈ P := by
    obtain ⟨b,hb⟩ := isCompact_univ.exists_bound_of_continuousOn y.continuous.continuousOn
    refine ⟨T.rangeRestrict (b • u), ?_⟩
    change 0 ≤ T (b • u) + y
    intro x
    change 0 ≤ (T (b • u) + y) x
    rw [map_smul,CompactlySupportedContinuousMap.add_apply,CompactlySupportedContinuousMap.smul_apply,hu,smul_eq_mul,mul_one]
    have hx : ‖y x‖ ≤ b := hb x (mem_univ _)
    rw [Real.norm_eq_abs] at hx
    linarith only [(abs_le.mp hx).1]
  obtain ⟨G,hG,hp⟩ := riesz_extension P f hf hco
  let Λ : C_c(S,ℝ) →ₚ[ℝ] ℝ := PositiveLinearMap.mk₀ G (fun x hx => hp x hx)
  refine ⟨RealRMK.rieszMeasure Λ,inferInstance,fun v => ?_⟩
  rw [RealRMK.integral_rieszMeasure]
  change J v = G (T.rangeRestrict v : C_c(S,ℝ))
  rw [hG (T.rangeRestrict v)]
  exact fac _ _ (hr (T.rangeRestrict v)).symm

end Crossing.Contact
end
