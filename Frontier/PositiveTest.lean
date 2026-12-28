import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
open Set Filter MeasureTheory
open scoped Topology CompactlySupported
noncomputable section
namespace Crossing.Contact
open CompactlySupportedContinuousMap
variable {S D : Type*} [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S]
  [MeasurableSpace S] [BorelSpace S] [AddCommGroup D] [Module ℝ D]

/-- Positive tests which dominate compactly supported continuous functions give a
regular representing measure. No uniform bound on the total mass is required. -/
theorem positive_test_representation (T : D →ₗ[ℝ] C_c(S,ℝ)) (J : D →ₗ[ℝ] ℝ)
    (majorize : ∀ y : C_c(S,ℝ), ∃ v, 0 ≤ T v + y)
    (nn : ∀ v, (∀ x, 0 ≤ T v x) → 0 ≤ J v) :
    ∃ σ : Measure S, σ.Regular ∧ ∀ v, J v = ∫ x, T v x ∂σ := by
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
    obtain ⟨v,hv⟩ := majorize y
    exact ⟨T.rangeRestrict v,hv⟩
  obtain ⟨G,hG,hp⟩ := riesz_extension P f hf hco
  let Λ : C_c(S,ℝ) →ₚ[ℝ] ℝ := PositiveLinearMap.mk₀ G (fun x hx => hp x hx)
  refine ⟨RealRMK.rieszMeasure Λ,inferInstance,fun v => ?_⟩
  rw [RealRMK.integral_rieszMeasure]
  change J v = G (T.rangeRestrict v : C_c(S,ℝ))
  rw [hG (T.rangeRestrict v)]
  exact fac _ _ (hr (T.rangeRestrict v)).symm

end Crossing.Contact
end
