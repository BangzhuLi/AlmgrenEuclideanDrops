import Frontier.TranslatePlanFibre
import Frontier.BoundedExistence

/-! Paper I, plans to translates. The real costs are integrable for every
coupling, even when the representative of K+a is not bounded. -/
open Set Filter MeasureTheory
open scoped ENNReal
noncomputable section
namespace Crossing.Contact

variable {n : ℕ} {K E : Set (Model.X n)} {v : ℝ} {a : Model.X n}
  {g : Model.X n → ℝ} {π ρ : Measure (Model.X n × Model.X n)}


/-- The correction from moving the target is a first-marginal integral.
Keeping this term makes the identity applicable before balance is used. -/
theorem translated_cost_unbalanced (hg : ConvexOn ℝ univ g) (hk : IsCompact K)
    (ha : E =ᵐ[volume] ((fun x => x+a) '' K)) (hπ : Model.coupling K E π) :
    Integrable (bregmanCost g) π ∧ Integrable (translatedRemainder g a) π ∧
    (∫ z, bregmanCost g z ∂π) =
      (∫ y in (fun x => x+a) '' K, g y) - (∫ x in K, g x)
      - (∫ x in K, inner ℝ (gradient g x) a) + ∫ z, translatedRemainder g a z ∂π := by
  let T := (fun x => x+a) '' K
  have ht : IsCompact T := hk.image (continuous_id.add continuous_const)
  have hpt : Model.coupling K T π :=
    ⟨hπ.1,hπ.2.1,hπ.2.2.trans (Measure.restrict_congr_set ha)⟩
  have hl := coupling_linear_integrable_convex hg hk ht.isBounded ht.measurableSet hpt
  have hi : IntegrableOn g K := hg.locallyLipschitz.continuous.continuousOn.integrableOn_compact hk
  have hj : IntegrableOn g T := hg.locallyLipschitz.continuous.continuousOn.integrableOn_compact ht
  obtain ⟨hb,hcost⟩ := integral_bregmanCost hpt hi hj hl
  obtain ⟨hs,hs'⟩ := lift_marginal_integral (measurable_snd.sub_const a)
    (translated_marginal_back hk.measurableSet ha hπ) hi
  obtain ⟨hx,hx'⟩ := lift_marginal_integral measurable_fst hπ.2.1 hi
  obtain ⟨hu,hu'⟩ := lift_marginal_integral measurable_fst hπ.2.1
    (convex_direction_integrable hg hk a)
  have hsx : Integrable (fun z => g (z.2-a)-g z.1) π := hs.sub hx
  have hlu : Integrable (fun z => Model.linearCost g z - inner ℝ (gradient g z.1) a) π :=
    hl.sub hu
  have hid : translatedRemainder g a =
      fun z => (g (z.2-a)-g z.1) - (Model.linearCost g z - inner ℝ (gradient g z.1) a) := by
    funext z
    change g (z.2-a) - g z.1 - inner ℝ (gradient g z.1) (z.2-a-z.1) = _
    rw [sub_right_comm z.2 a z.1,inner_sub_right]
    rfl
  refine ⟨hb,by rw [hid]; exact hsx.sub hlu,?_⟩
  rw [hcost,hid,integral_sub hsx hlu,integral_sub hs hx,integral_sub hl hu,hs',hx',hu']
  unfold T
  ring

theorem translated_bregman_real (hn : 1 ≤ n) (hv : 0 < v) (hg : Model.potential g)
    (hm : Model.convexMin g v K) (ha : E =ᵐ[volume] ((fun x => x+a) '' K))
    (hπ : Model.coupling K E π) :
    Integrable (bregmanCost g) π ∧ Integrable (translatedRemainder g a) π ∧
    (∫ z, bregmanCost g z ∂π) =
      (∫ y in (fun x => x+a) '' K, g y) - (∫ x in K, g x)
      + ∫ z, translatedRemainder g a z ∂π := by
  obtain ⟨hi,hj,h⟩ := translated_cost_unbalanced hg.1 hm.1.1 ha hπ
  have hz := (translate_balance_of_bounded_comparison hg.1 hm.1 a
    (fun _ => convex_min_bounded_comparison hn hv hg hm)).1
  rw [hz,sub_zero] at h
  exact ⟨hi,hj,h⟩

/-- R53, equation E.9. The null-set choice of translated target is immaterial. -/
theorem translated_bregman_identity (hn : 1 ≤ n) (hv : 0 < v) (hg : Model.potential g)
    (hm : Model.convexMin g v K) (ha : E =ᵐ[volume] ((fun x => x+a) '' K))
    (hπ : Model.coupling K E π) :
    ((∫ z, bregmanCost g z ∂π : ℝ) : EReal) =
      Model.energy g E - Model.energy g K +
      ((∫ z, bregmanCost g (z.1,z.2-a) ∂π : ℝ) : EReal) := by
  have ht : IsCompact ((fun x => x+a) '' K) :=
    hm.1.1.image (continuous_id.add continuous_const)
  have hk : Model.finitePerimeter K := ⟨hm.1.1.measurableSet,body_perimeter_lt_top hm.1⟩
  have hf : Model.finitePerimeter ((fun x => x+a) '' K) :=
    ⟨ht.measurableSet, by rw [perimeter_translation]; exact hk.2⟩
  rw [(translated_bregman_real hn hv hg hm ha hπ).2.2,energy_congr_ae g ha,
    energy_eq_real_bounded hf ht.isBounded hg,energy_eq_real_bounded hk hm.1.1.isBounded hg,
    perimeter_translation,← EReal.coe_sub,← EReal.coe_add,EReal.coe_eq_coe_iff]
  unfold translatedRemainder
  ring

end Crossing.Contact
end
