module

public import Frontier.Optimality

@[expose] public section

/-! Localization of a maximizing plan. No global second moments are
required, since each bounded restriction has finite quadratic cost. -/
open Set Filter MeasureTheory MeasureTheory.Measure
open scoped NNReal ENNReal
noncomputable section
namespace Crossing.OT
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [MeasurableSpace X]
    {π : Measure (X × X)}

def dotCost (z : X × X) : ℝ := inner ℝ z.1 z.2

def DotOptimal (π : Measure (X × X)) : Prop :=
  Integrable dotCost π ∧
    ∀ ρ : Measure (X × X), ρ.map Prod.fst = π.map Prod.fst →
      ρ.map Prod.snd = π.map Prod.snd → Integrable dotCost ρ →
        (∫ z, dotCost z ∂ρ) ≤ ∫ z, dotCost z ∂π

theorem DotOptimal.restrict (h : DotOptimal π) {U : Set (X × X)} (hu : MeasurableSet U) :
    DotOptimal (π.restrict U) := by
  refine ⟨h.1.mono_measure restrict_le_self,?_⟩
  intro ρ h₁ h₂ hρ
  have hi : Integrable dotCost (π.restrict Uᶜ) := h.1.mono_measure restrict_le_self
  have hsum : π.restrict U + π.restrict Uᶜ = π := restrict_add_restrict_compl hu
  have ha := h.2 (ρ + π.restrict Uᶜ)
    (by rw [Measure.map_add _ _ measurable_fst,h₁,← Measure.map_add _ _ measurable_fst,hsum])
    (by rw [Measure.map_add _ _ measurable_snd,h₂,← Measure.map_add _ _ measurable_snd,hsum])
    (hρ.add_measure hi)
  rw [integral_add_measure hρ hi] at ha
  have htotal : (∫ z, dotCost z ∂π) =
      (∫ z, dotCost z ∂π.restrict U) + (∫ z, dotCost z ∂π.restrict Uᶜ) :=
    (congrArg (fun μ => ∫ z, dotCost z ∂μ) hsum.symm).trans
      (integral_add_measure (h.1.mono_measure restrict_le_self) hi)
  exact le_of_add_le_add_right (ha.trans_eq htotal)

theorem dot_quadratic_identity {π : Measure (X × X)}
    (h₁ : Integrable (fun x => ‖x‖ ^ 2) (π.map Prod.fst))
    (h₂ : Integrable (fun x => ‖x‖ ^ 2) (π.map Prod.snd))
    (hq : Integrable quadratic π) :
    Integrable dotCost π ∧
      2 * (∫ z, dotCost z ∂π) = (∫ x, ‖x‖ ^ 2 ∂π.map Prod.fst) +
        (∫ y, ‖y‖ ^ 2 ∂π.map Prod.snd) - ∫ z, quadratic z ∂π := by
  have hf : Integrable (fun z : X × X => ‖z.1‖^2) π :=
    (integrable_map_measure h₁.aestronglyMeasurable measurable_fst.aemeasurable).mp h₁
  have hs : Integrable (fun z : X × X => ‖z.2‖^2) π :=
    (integrable_map_measure h₂.aestronglyMeasurable measurable_snd.aemeasurable).mp h₂
  have heq : (fun z : X × X => 2 * dotCost z) =
      fun z => ‖z.1‖^2 + ‖z.2‖^2 - quadratic z := by
    ext z
    rw [quadratic,dotCost,norm_sub_sq_real]
    ring
  have hint : Integrable (fun z => 2 * dotCost z) π := by
    rw [heq]
    exact (hf.add hs).sub hq
  constructor
  · simpa only [← mul_assoc,inv_mul_cancel₀ (by norm_num : (2:ℝ) ≠ 0),one_mul] using
      (hint.const_mul (2:ℝ)⁻¹)
  have hj : Integrable (fun z : X × X => ‖z.1‖^2 + ‖z.2‖^2) π := hf.add hs
  rw [← integral_const_mul,heq,integral_sub hj hq,
    integral_add hf hs,integral_map measurable_fst.aemeasurable h₁.aestronglyMeasurable,
    integral_map measurable_snd.aemeasurable h₂.aestronglyMeasurable]

end Crossing.OT
end
