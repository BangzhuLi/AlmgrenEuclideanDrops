import Frontier.BoundedTraceRepresentation
import Frontier.FluxSaturation

/-! A finite-perimeter, finite-volume set admits an oriented perimeter
measure on positions and unit vectors. The representation recovers
the full variational perimeter. It makes no rectifiability assertion. -/
open Set MeasureTheory LiMath.Analysis
open scoped ENNReal Topology
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {E : Set (Model.X n)}

/-- Gauss' formula for every bounded C¹ field with integrable divergence,
including on unbounded targets. No regularity of the boundary is required. -/
theorem exists_fluxBoundary (hn : 1 ≤ n) (he : Model.finitePerimeter E)
    (hv : volume E ≠ ⊤) : ∃ σ, FluxBoundary E σ := by
  let : SigmaCompactSpace (normalPairs n) := (normalPairs_closed n).sigmaCompactSpace
  have hu (z : normalPairs n) : orientedTrace E (1,0) z = 1 := by
    change 1 - inner ℝ z.val.2 (0:Model.X n) = 1
    rw [inner_zero_right,sub_zero]
  obtain ⟨μ,hμ,h⟩ := bounded_trace_representation (orientedTrace E) (signedDiv E)
    orientedTrace_continuous orientedTrace_bounded (1,0) hu
    (orientedTrace_pos hn he hv) (flux_saturates E)
  let i : normalPairs n → Model.X n × Model.X n := Subtype.val
  have hi : MeasurableEmbedding i := MeasurableEmbedding.subtype_coe
    (normalPairs_closed n).measurableSet
  refine ⟨μ.map i,?_,?_,?_⟩
  · have hm := h (1,0)
    simp only [hu,integral_const,smul_eq_mul,mul_one,Measure.real] at hm
    change 1 * (Model.perimeter E).toReal - totalDiv E 0 = _ at hm
    rw [one_mul,map_zero,sub_zero] at hm
    rw [Measure.map_apply hi.measurable MeasurableSet.univ,preimage_univ]
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ univ) he.2.ne).mp hm.symm
  · rw [hi.ae_map_iff]
    exact Filter.Eventually.of_forall fun z => z.property
  intro V hV hb hiV
  let v : fluxFields E := ⟨V,hV,hb,hiV⟩
  have h₁ := h (0,-v)
  have h₂ (z : normalPairs n) :
      orientedTrace E (0,-v) z = inner ℝ z.val.2 (V z.val.1) := by
    change 0 - inner ℝ z.val.2 (-V z.val.1) = _
    rw [inner_neg_right,zero_sub,neg_neg]
  simp only [h₂] at h₁
  change 0 * (Model.perimeter E).toReal - totalDiv E (-v) = _ at h₁
  rw [map_neg,zero_mul,zero_sub,neg_neg] at h₁
  rw [hi.integral_map]
  exact h₁

end Crossing.Contact
end
