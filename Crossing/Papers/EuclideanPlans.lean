import Frontier.TranslatePlanUnique
import Frontier.ConditionalPlan
import Frontier.MeasurableDrops

/-! Paper I, Proposition 7.4. Translate costs are computed with
unnormalized mass. Only the conditional law uses normalized volume. -/
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal
noncomputable section
namespace Crossing.Papers.EuclideanDrops
open Crossing.Contact

theorem plans {n : ℕ} (hn : 2 ≤ n) {v : ℝ} (hv : 0 < v)
    {g : Model.X n → ℝ} (hg : Model.potential g)
    {K E : Set (Model.X n)} (hk : Model.body K) (hK : Model.minimizer g v K)
    {a : Model.X n} (ha : E =ᵐ[volume] ((fun x => x+a) '' K)) :
    (Model.energy g K + (Model.bregman g K E : EReal) = Model.energy g E) ∧
    (∀ π, Model.coupling K E π →
      Integrable (bregmanCost g) π ∧ Integrable (translatedRemainder g a) π ∧
      (((∫ z, bregmanCost g z ∂π : ℝ) : EReal) =
        Model.energy g E - Model.energy g K +
          ((∫ z, bregmanCost g (z.1,z.2-a) ∂π : ℝ) : EReal)) ∧
      (((∫⁻ z, ENNReal.ofReal (bregmanCost g z) ∂π) = Model.bregman g K E) ↔
        ∀ᵐ z ∂π, gradient g (z.2-a) = gradient g z.1)) ∧
    ((∃! π, Model.coupling K E π ∧
      (∫⁻ z, ENNReal.ofReal (bregmanCost g z) ∂π) = Model.bregman g K E) ↔
      ∀ᵐ y ∂(bodyProbability K).map (gradient g),
        ∃ x : Model.X n, condDistrib id (gradient g) (bodyProbability K) y = Measure.dirac x) := by
  have h1 : 1 ≤ n := by omega
  have hm := convexMin_of_body_minimizer hk hK
  refine ⟨?_,fun _ hπ => ⟨(translated_bregman_real h1 hv hg hm ha hπ).1,
    (translated_bregman_real h1 hv hg hm ha hπ).2.1,translated_bregman_identity h1 hv hg hm ha hπ,
    translated_plan_optimal_iff h1 hv hg hm ha hπ⟩,
    (translated_plan_unique_iff_diagonal h1 hv hg hm ha).trans
      (gradient_fibre_diagonal_iff (g := g) hk)⟩
  have ht : IsCompact ((fun x => x+a) '' K) :=
    hk.1.image (continuous_id.add continuous_const)
  have hT : Model.finitePerimeter ((fun x => x+a) '' K) :=
    ⟨ht.measurableSet, by rw [perimeter_translation]; exact hK.1.2.1.2⟩
  obtain ⟨hd,hv'⟩ := translated_bregman_value h1 hv hg hm ha
  rw [hv',energy_congr_ae g ha,energy_eq_real_bounded hT ht.isBounded hg,
    energy_eq_real_bounded hK.1.2.1 hk.1.isBounded hg,perimeter_translation,
    EReal.coe_ennreal_ofReal,max_eq_left hd,← EReal.coe_add,EReal.coe_eq_coe_iff]
  ring

end Crossing.Papers.EuclideanDrops
end
