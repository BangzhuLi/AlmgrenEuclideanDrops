import Frontier.OrientedTrace

/-! Compact tests capture the whole mass, by the *definition* of the
De Giorgi perimeter. -/
open Set Filter Metric MeasureTheory LiMath.Analysis
open scoped ENNReal Topology
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {E : Set (Model.X n)} {V : Model.X n → Model.X n}

theorem compact_flux_field (E : Set (Model.X n)) (ht : Model.test V univ) :
    V ∈ fluxFields E := by
  refine ⟨ht.1,⟨1,ht.2.2.2⟩,?_⟩
  let L : (Model.X n →L[ℝ] Model.X n) → ℝ :=
    fun A => LinearMap.trace ℝ (Model.X n) A.toLinearMap
  have hz : L 0 = 0 := by simp [L]
  have h : HasCompactSupport (traceDiv V) := (ht.2.1.fderiv ℝ).comp_left hz
  exact ((traceDiv_continuous_C1 ht.1).integrable_of_hasCompactSupport
    (μ := volume) h).integrableOn

theorem flux_compact_trace (v : fluxFields E) (h : HasCompactSupport v.val) :
    HasCompactSupport (orientedTrace E (0,-v)) := by
  have hc := (normalPairs_closed n).isClosedEmbedding_subtypeVal.isCompact_preimage
    (h.isCompact.prod (isCompact_sphere (0:Model.X n) 1))
  refine HasCompactSupport.intro hc ?_
  intro z hz
  have out : z.val.1 ∉ tsupport v.val := by
    intro hmem
    apply hz
    exact ⟨hmem,mem_sphere_zero_iff_norm.mpr z.property⟩
  have hv : v.val z.val.1 = 0 := by
    by_contra hv
    exact out (subset_closure (show z.val.1 ∈ Function.support v.val from hv))
  change 0 - inner ℝ z.val.2 (-v.val z.val.1) = 0
  rw [hv,neg_zero,inner_zero_right,sub_zero]

theorem flux_saturates (E : Set (Model.X n)) (b : ℝ) (hb : 0 ≤ b)
    (hh : ∀ w, HasCompactSupport (orientedTrace E w) →
      (∀ y, orientedTrace E w y ≤ 1) → signedDiv E w ≤ b) :
    signedDiv E (1,0) ≤ b := by
  have h : Model.perimeter E ≤ ENNReal.ofReal b := by
    refine iSup_le fun V => iSup_le fun ht => ?_
    let v : fluxFields E := ⟨V,compact_flux_field E ht⟩
    have h₁ (z : normalPairs n) : orientedTrace E (0,-v) z ≤ 1 := by
      change 0 - inner ℝ z.val.2 (-V z.val.1) ≤ 1
      rw [inner_neg_right,zero_sub,neg_neg]
      refine (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans ?_)
      rw [show ‖z.val.2‖ = 1 from z.property,one_mul]
      exact ht.2.2.2 _
    have hd := hh _ (flux_compact_trace v ht.2.1) h₁
    change 0 * (Model.perimeter E).toReal - totalDiv E (-v) ≤ b at hd
    rw [map_neg,zero_mul,zero_sub,neg_neg] at hd
    simp only [divField_eq_traceDiv]
    exact ENNReal.ofReal_le_ofReal hd
  change 1 * (Model.perimeter E).toReal - totalDiv E 0 ≤ b
  rw [map_zero,one_mul,sub_zero]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq (ENNReal.toReal_ofReal hb)

end Crossing.Contact
end
