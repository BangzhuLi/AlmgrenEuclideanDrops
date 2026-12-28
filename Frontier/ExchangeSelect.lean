import Frontier.ExchangeMarginals

/-! Select a preferred destination measurably for the first source.
Keep a second destination for an independent source with mean score zero. -/
open Set Filter MeasureTheory MeasureTheory.Measure
open scoped ENNReal
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {p : Model.X n → Model.X n}
    {μ ν δ : Measure (Model.X n)} {v m : ℝ≥0∞}

theorem exchange_select
    (hp : Continuous p) :
    ∃ f g : Model.X n × Model.X n × Model.X n → Model.X n,
    Measurable f ∧ Measurable g ∧
    (∀ z, (f z = z.1 ∧ g z = z.2.2) ∨ (f z = z.2.2 ∧ g z = z.1)) ∧
    ∀ z, inner ℝ (p z.2.1) (f z) = max (inner ℝ (p z.2.1) z.1) (inner ℝ (p z.2.1) z.2.2) := by
  classical
  let A := {z : Model.X n × Model.X n × Model.X n |
    inner ℝ (p z.2.1) z.2.2 ≤ inner ℝ (p z.2.1) z.1}
  have h₁ : Continuous (fun z : Model.X n × Model.X n × Model.X n => p z.2.1) :=
    hp.comp (continuous_fst.comp continuous_snd)
  have h₂ : Continuous (fun z : Model.X n × Model.X n × Model.X n => z.2.2) :=
    continuous_snd.comp continuous_snd
  have hA : MeasurableSet A := measurableSet_le (h₁.inner h₂).measurable (h₁.inner continuous_fst).measurable
  refine ⟨A.piecewise Prod.fst (fun z => z.2.2), A.piecewise (fun z => z.2.2) Prod.fst,
    measurable_fst.piecewise hA h₂.measurable,h₂.measurable.piecewise hA measurable_fst,?_,?_⟩
  · intro z
    by_cases h : z ∈ A <;> simp [Set.piecewise,h]
  · intro z
    by_cases h : z ∈ A
    · simp only [Set.piecewise,ite_eq_left h,max_eq_left (show inner ℝ (p z.2.1) z.2.2 ≤ inner ℝ (p z.2.1) z.1 from h)]
    · have h' : inner ℝ (p z.2.1) z.1 ≤ inner ℝ (p z.2.1) z.2.2 := le_of_not_ge h
      simp only [Set.piecewise,ite_eq_right h,max_eq_right h']

theorem exchange_integral [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure δ]
    {f g : Model.X n × Model.X n × Model.X n → Model.X n}
    (hp : Continuous p) (hb : ∀ u, (∫ x, inner ℝ (p x) u ∂μ) = 0)
    (hf : Measurable f)
    (hmax : ∀ z, inner ℝ (p z.2.1) (f z) =
      max (inner ℝ (p z.2.1) z.1) (inner ℝ (p z.2.1) z.2.2))
    (hm : μ univ ≠ 0)
    (hi : Integrable (fun z => inner ℝ (p z.1) z.2) (exchangePlan μ ν δ f g)) :
    let M := fun z : Model.X n × Model.X n × Model.X n =>
      max (inner ℝ (p z.2.1) z.1) (inner ℝ (p z.2.1) z.2.2)
    Integrable M (δ.prod (μ.prod ν)) ∧
    (∫ z, inner ℝ (p z.1) z.2 ∂exchangePlan μ ν δ f g) =
      (μ univ).toReal * ∫ z, M z ∂δ.prod (μ.prod ν) := by
  let ξ := δ.prod (μ.prod ν)
  let W := fun z : Model.X n × Model.X n × Model.X n => (z.2.1,f z)
  have hw : Measurable W := (measurable_fst.comp measurable_snd).prodMk hf
  let F := fun z : Model.X n × Model.X n => inner ℝ (p z.1) z.2
  have hF : Continuous F := (hp.comp continuous_fst).inner continuous_snd
  obtain ⟨hl,hr⟩ := integrable_add_measure.mp hi
  have h₁ : Integrable F (ξ.map W) :=
    (integrable_smul_measure hm (measure_ne_top _ _)).mp hl
  have heq : (∫ z, F z ∂μ.prod (ξ.map g)) = 0 := by
    rw [integral_prod_symm F hr]
    simp only [F,hb,integral_zero]
  have h₀ := (integrable_map_measure hF.aestronglyMeasurable hw.aemeasurable).mp h₁
  have hid : F ∘ W = fun z => max (inner ℝ (p z.2.1) z.1) (inner ℝ (p z.2.1) z.2.2) :=
    funext hmax
  rw [hid] at h₀
  refine ⟨h₀,?_⟩
  change (∫ z, F z ∂((μ univ) • ξ.map W + μ.prod (ξ.map g))) = _
  rw [integral_add_measure hl hr,heq,add_zero,integral_smul_measure,
    integral_map hw.aemeasurable hF.aestronglyMeasurable,smul_eq_mul]
  exact congrArg ((μ univ).toReal * ·) (integral_congr_ae (Eventually.of_forall hmax))

end Crossing.Contact
end
