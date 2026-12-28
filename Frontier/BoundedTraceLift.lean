import Frontier.TraceRepresentation
import Mathlib.Topology.Separation.CompletelyRegular

/-! Compactifying bounded continuous traces without imposing a common
modulus at infinity. All continuations are uniquely determined on the
dense copy of the original space. -/
open Set Filter MeasureTheory Topology
open scoped Topology CompactlySupported
noncomputable section
namespace Crossing.Contact
open CompactlySupportedContinuousMap
variable {Y D : Type*} [TopologicalSpace Y] [AddCommGroup D] [Module ℝ D]

theorem bounded_trace_lift (T : D →ₗ[ℝ] (Y → ℝ))
    (hc : ∀ v, Continuous (T v)) (hb : ∀ v, ∃ b : ℝ, ∀ y, |T v y| ≤ b) :
    ∃ A : D →ₗ[ℝ] C_c(StoneCech Y,ℝ), ∀ v y, A v (stoneCechUnit y) = T v y := by
  have step (v : D) : ∃ f : C_c(StoneCech Y,ℝ), ∀ y, f (stoneCechUnit y) = T v y := by
    obtain ⟨b,hb⟩ := hb v
    let g : Y → Icc (-b) b := fun y => ⟨T v y,abs_le.mp (hb y)⟩
    have hg : Continuous g := (hc v).subtype_mk _
    let f : StoneCech Y → ℝ := fun x => (stoneCechExtend hg x).val
    have hf : Continuous f := continuous_subtype_val.comp (continuous_stoneCechExtend hg)
    refine ⟨⟨⟨f,hf⟩,HasCompactSupport.of_compactSpace _⟩,fun y => ?_⟩
    change (stoneCechExtend hg (stoneCechUnit y)).val = _
    rw [stoneCechExtend_stoneCechUnit]
  choose A hA using step
  let L : D →ₗ[ℝ] C_c(StoneCech Y,ℝ) :=
    { toFun := A
      map_add' := by
        intro v w
        have he := denseRange_stoneCechUnit.equalizer (A (v+w)).continuous
          (A v + A w).continuous (by
            funext y
            change A (v+w) (stoneCechUnit y) = A v (stoneCechUnit y) + A w (stoneCechUnit y)
            rw [hA,hA,hA,map_add,Pi.add_apply])
        exact DFunLike.ext' he
      map_smul' := by
        intro c v
        have he := denseRange_stoneCechUnit.equalizer (A (c • v)).continuous
          (c • A v).continuous (by
            funext y
            change A (c • v) (stoneCechUnit y) = c • A v (stoneCechUnit y)
            rw [hA,hA,map_smul,Pi.smul_apply])
        exact DFunLike.ext' he }
  exact ⟨L,hA⟩

end Crossing.Contact
end
