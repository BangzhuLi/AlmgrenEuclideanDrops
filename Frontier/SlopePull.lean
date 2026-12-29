module

public import Frontier.SlopeRegular

@[expose] public section

/-! A source integral on the actual graph equals the regular inverse
pairing. All measurability is for the given volume representatives. -/
open Set Filter MeasureTheory Metric LiMath.Analysis
open MeasureTheory.Measure
open scoped Topology ContDiff NNReal ENNReal
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian Crossing.Alex
variable {n : ℕ} {K E : Set (Model.X n)} {p T q V : Model.X n → Model.X n}
  {φ Φ ψ β J g : Model.X n → ℝ} {H U : Model.X n → Model.X n →L[ℝ] Model.X n}
  {B R L : ℝ≥0} {C A M : ℝ}

variable {χ : Model.X n → ℝ} {P : Model.X n × Model.X n → Model.X n}
  {D Q : Model.X n →L[ℝ] Model.X n} {y z x e : Model.X n}
  {b s d : ℝ}

theorem slope_pair_integral (hk : IsCompact K) (hp : ContinuousOn p K)
    (ht : TransportConclusion volume K E p φ Φ ψ H U L R)
    (hT : LipschitzWith B T) (hi : LeftInvOn T p K)
    (hV : ContDiff ℝ 1 V) (hg : Continuous g) :
    Measurable (fun y => g (y - T (gradient ψ y)) * Model.divField V (T (gradient ψ y))) ∧
    (∫ x in K, g (gradient Φ (p x) - x) * Model.divField V x) =
      ∫ y in E, g (y - T (gradient ψ y)) * Model.divField V (T (gradient ψ y)) := by
  let X := fun y => T (gradient ψ y)
  let F := fun y => g (y - X y) * Model.divField V (X y)
  have hm : Measurable X := hT.continuous.measurable.comp (gradient_measurable ψ)
  have h₁ : Measurable (Model.divField V) := by
    rw [show Model.divField V = traceDiv V from funext (divField_eq_traceDiv V)]
    exact (traceDiv_continuous_C1 hV).measurable
  have hf : Measurable F := (hg.measurable.comp (measurable_id.sub hm)).mul (h₁.comp hm)
  have hy := (gradient_measurable Φ).comp_aemeasurable
    (hp.aemeasurable (μ := volume) hk.measurableSet)
  refine ⟨hf,?_⟩
  change _ = ∫ y in E, F y
  rw [← ht.push,integral_map hy hf.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards [ht.identities,ae_restrict_mem hk.measurableSet] with x hx hx'
  simp only [Function.comp_apply,F,X,hx.1,hi hx']

theorem slope_pair_budget {f u t : Model.X n → ℝ} {p₀ : ℝ}
    (hm : 0 ≤ M) (hc : 0 ≤ C)
    (hf : CompensatedPair (volume.restrict E) p₀ C A
      (fun y => inverseCost (gradient ψ y) (U y)) f)
    (hl : p₀ - (∫ y in E, inverseCost (gradient ψ y) (U y)) ≤ d)
    (hu : Measurable u) (ht : IntegrableOn t E)
    (hb : (∫ y in E, t y) ≤ b * Real.sqrt d)
    (he : ∀ᵐ y ∂volume.restrict E, |f y - u y| ≤ M * t y) :
    |∫ y in E, u y| ≤ C * d + M * (b * Real.sqrt d) := by
  have hi : IntegrableOn (fun y => f y - u y) E :=
    (ht.const_mul M).mono' (hf.fint.1.sub hu.aestronglyMeasurable) (by
      filter_upwards [he] with y hy
      rw [Real.norm_eq_abs]
      exact hy)
  have hu' : IntegrableOn u E := by
    simpa only [IntegrableOn,Pi.sub_def,sub_sub_cancel] using hf.fint.sub hi
  have h' : |∫ y in E, f y - u y| ≤ M * (b * Real.sqrt d) := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (ht.const_mul M) ?_).trans ?_
    · filter_upwards [he] with y hy
      rw [Real.norm_eq_abs]
      exact hy
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hb hm
  rw [integral_sub hf.fint hu'] at h'
  have hh := hf.slack.trans (mul_le_mul_of_nonneg_left hl hc)
  refine (le_trans (b := |(∫ y in E, f y) - ((∫ y in E, f y) - (∫ y in E, u y))|)
    (by rw [sub_sub_cancel]) ((abs_sub _ _).trans (add_le_add hh h')))

end Crossing.Contact
end
