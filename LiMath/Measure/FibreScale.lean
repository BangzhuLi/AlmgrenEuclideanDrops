import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Measure.Module
import Mathlib.MeasureTheory.Measure.Prod

/-! Rescaling the two marginals and the plan by the same factor.
No conditional probability kernel needs to be rescaled. -/

open Set MeasureTheory
open scoped ENNReal
noncomputable section
namespace LiMath.Measure.Fibres

variable {X Y : Type*} [MeasurableSpace X]

def normalized (μ : Measure X) : Measure X :=
  (μ univ)⁻¹ • μ

instance normalized_finite (μ : Measure X) : IsFiniteMeasure (normalized μ) := by
  constructor
  rw [normalized, Measure.smul_apply, smul_eq_mul]
  by_cases h : μ univ = 0
  · simp [h]
  by_cases h' : μ univ = ⊤
  · simp [h']
  rw [ENNReal.inv_mul_cancel h h']
  exact ENNReal.one_lt_top

theorem normalized_probability {μ : Measure X} [IsFiniteMeasure μ] (hμ : μ univ ≠ 0) :
    IsProbabilityMeasure (normalized μ) := by
  constructor
  rw [normalized, Measure.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hμ (measure_ne_top μ univ)]

/-- The diagonal plan is the only self-coupling carried by the fibres of p. -/
def UniqueOnFibres (μ : Measure X) (p : X → Y) : Prop :=
  ∀ π : Measure (X × X), π.map Prod.fst = μ → π.map Prod.snd = μ →
    (∀ᵐ z ∂π, p z.1 = p z.2) → π = μ.map (fun x => (x,x))

theorem UniqueOnFibres.scale {μ : Measure X} {p : X → Y} (h : UniqueOnFibres μ p)
    {a b : ℝ≥0∞} (hab : b * a = 1) : UniqueOnFibres (a • μ) p := by
  intro π hx hy hp
  have hπ : b • π = μ.map (fun x => (x,x)) := by
    apply h
    · rw [Measure.map_smul b measurable_fst.aemeasurable, hx, smul_smul, hab, one_smul]
    · rw [Measure.map_smul b measurable_snd.aemeasurable, hy, smul_smul, hab, one_smul]
    · exact Measure.ae_smul_measure hp b
  calc
    π = a • b • π := by rw [smul_smul, mul_comm, hab, one_smul]
    _ = (a • μ).map (fun x => (x,x)) := by
      rw [hπ]
      exact (Measure.map_smul a (measurable_id.prodMk measurable_id).aemeasurable).symm

theorem unique_on_fibres_normalized_iff (μ : Measure X) [IsFiniteMeasure μ]
    (p : X → Y) (hμ : μ univ ≠ 0) :
    UniqueOnFibres μ p ↔ UniqueOnFibres (normalized μ) p := by
  have h := ENNReal.mul_inv_cancel hμ (measure_ne_top μ univ)
  refine ⟨fun H => H.scale h, fun H => ?_⟩
  have hs := H.scale (ENNReal.inv_mul_cancel hμ (measure_ne_top μ univ))
  rwa [normalized, smul_smul, h, one_smul] at hs

end LiMath.Measure.Fibres
end
