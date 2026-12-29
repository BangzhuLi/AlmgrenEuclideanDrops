module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.InnerProductSpace.Basic

@[expose] public section
open MeasureTheory MeasureTheory.Measure Set Filter
open scoped NNReal ENNReal
noncomputable section
namespace Crossing.OT
variable {X : Type*} [MeasurableSpace X]

/-- Independently combine the source of the next block with the target
of the current block. The blocks may overlap. -/
def rewire (A B : Measure (X × X)) : Measure (X × X) :=
  (B.map Prod.fst).prod (A.map Prod.snd)

variable (A B : Measure (X × X)) [IsProbabilityMeasure A] [IsProbabilityMeasure B]

instance rewire_probability : IsProbabilityMeasure (rewire A B) := by
  have : IsProbabilityMeasure (B.map Prod.fst) :=
    ⟨by simp [Measure.map_apply measurable_fst]⟩
  have : IsProbabilityMeasure (A.map Prod.snd) :=
    ⟨by simp [Measure.map_apply measurable_snd]⟩
  unfold rewire
  infer_instance

omit [IsProbabilityMeasure B] in
theorem rewire_fst : (rewire A B).map Prod.fst = B.map Prod.fst := by
  unfold rewire
  simp [Measure.map_fst_prod]

theorem rewire_snd : (rewire A B).map Prod.snd = A.map Prod.snd := by
  unfold rewire
  simp [Measure.map_snd_prod]

variable [MetricSpace X] [BorelSpace X] [SecondCountableTopology X]

theorem rewire_near {a b : X × X} {r : ℝ}
    (ha : ∀ᵐ x ∂A, dist x a < r) (hb : ∀ᵐ y ∂B, dist y b < r) :
    ∀ᵐ z ∂rewire A B, dist z (b.1, a.2) < r := by
  have h₁ : ∀ᵐ x ∂(rewire A B).map Prod.fst, dist x b.1 < r := by
    rw [rewire_fst]
    apply (ae_map_iff measurable_fst.aemeasurable (measurableSet_lt
      (measurable_id.dist measurable_const) measurable_const)).mpr
    exact hb.mono fun x hx => lt_of_le_of_lt (le_max_left _ _) hx
  have h₂ : ∀ᵐ y ∂(rewire A B).map Prod.snd, dist y a.2 < r := by
    rw [rewire_snd]
    apply (ae_map_iff measurable_snd.aemeasurable (measurableSet_lt
      (measurable_id.dist measurable_const) measurable_const)).mpr
    exact ha.mono fun x hx => lt_of_le_of_lt (le_max_right _ _) hx
  filter_upwards [ae_of_ae_map measurable_fst.aemeasurable h₁,
    ae_of_ae_map measurable_snd.aemeasurable h₂] with z hz hz'
  exact max_lt hz hz'

end Crossing.OT
