import Frontier.TranslatePlanMap
import Frontier.BregmanAE

/-! A tangent contact between differentiability points is equivalent to
coincidence of the two gradients. Both coordinates of any shifted joint
measure are differentiability points almost surely. -/
open Set Filter MeasureTheory
open scoped ENNReal
noncomputable section
namespace Crossing.Contact

variable {n : ℕ} {K E : Set (Model.X n)} {v : ℝ} {a : Model.X n}
  {g : Model.X n → ℝ} {π ρ : Measure (Model.X n × Model.X n)}


def translatedRemainder (g : Model.X n → ℝ) (a : Model.X n)
    (z : Model.X n × Model.X n) : ℝ := bregmanCost g (z.1,z.2-a)

theorem bregmanCost_eq_zero_iff_fibre (hg : ConvexOn ℝ univ g)
    {x y : Model.X n} (hx : DifferentiableAt ℝ g x) (hy : DifferentiableAt ℝ g y) :
    bregmanCost g (x,y) = 0 ↔ gradient g y = gradient g x := by
  have hs : OAI.WeakMTWTransport.IsSubgradientOn g univ x (gradient g x) :=
    OAI.WeakMTWTransport.ConvexProximal.gradient_subgradient hg hx.hasFDerivAt
  change g y - g x - inner ℝ (gradient g x) (y-x) = 0 ↔ _
  constructor
  · intro h
    apply Crossing.Alex.gradient_eq_of_support hy
    intro z hz
    have hh := hs z hz
    rw [inner_sub_right] at h hh ⊢
    linarith only [h,hh]
  intro he
  have h₁ := hs y (mem_univ _)
  have h₂ : g y + inner ℝ (gradient g y) (x-y) ≤ g x :=
    OAI.WeakMTWTransport.ConvexProximal.gradient_subgradient hg hy.hasFDerivAt
    x (mem_univ _)
  rw [he,inner_sub_right] at h₂
  rw [inner_sub_right] at h₁ ⊢
  linarith only [h₁,h₂]

theorem translated_coupling_differentiable (hg : ConvexOn ℝ univ g) (hk : MeasurableSet K)
    (ha : E =ᵐ[volume] ((fun x => x+a) '' K)) (hπ : Model.coupling K E π) :
    ∀ᵐ z ∂π, DifferentiableAt ℝ g z.1 ∧ DifferentiableAt ℝ g (z.2-a) := by
  let p := fun z : Model.X n × Model.X n => (z.2-a,z.1)
  have hp : Measurable p := (measurable_snd.sub_const a).prodMk measurable_fst
  have hρ : Model.coupling K K (π.map p) := by
    let _ := hπ.1
    refine ⟨inferInstance,?_,?_⟩
    · rw [Measure.map_map measurable_fst hp]
      exact translated_marginal_back hk ha hπ
    rw [Measure.map_map measurable_snd hp]
    exact hπ.2.1
  exact (coupling_differentiable_ae hg hπ).and
    (ae_of_ae_map hp.aemeasurable (coupling_differentiable_ae hg hρ))

theorem translatedRemainder_nonneg (hg : ConvexOn ℝ univ g) (hk : MeasurableSet K)
    (ha : E =ᵐ[volume] ((fun x => x+a) '' K)) (hπ : Model.coupling K E π) :
    0 ≤ᵐ[π] translatedRemainder g a := by
  have h := coupling_bregman_nonneg hg (translate_plan_back hk ha hπ)
  filter_upwards [ae_of_ae_map (planOffset_measurable (-a)).aemeasurable h] with z hz
  change 0 ≤ bregmanCost g (z.1,z.2-a)
  rw [sub_eq_add_neg]
  exact hz

theorem translatedRemainder_zero_iff (hg : ConvexOn ℝ univ g) (hk : MeasurableSet K)
    (ha : E =ᵐ[volume] ((fun x => x+a) '' K)) (hπ : Model.coupling K E π)
    (hi : Integrable (translatedRemainder g a) π) :
    ((∫ z, translatedRemainder g a z ∂π) = 0) ↔
      (∀ᵐ z ∂π, gradient g (z.2-a) = gradient g z.1) := by
  rw [integral_eq_zero_iff_of_nonneg_ae (translatedRemainder_nonneg hg hk ha hπ) hi]
  have h := translated_coupling_differentiable hg hk ha hπ
  constructor
  · intro hz
    filter_upwards [h,hz] with z hd he
    exact (bregmanCost_eq_zero_iff_fibre hg hd.1 hd.2).mp he
  intro he
  filter_upwards [h,he] with z hd hh
  exact (bregmanCost_eq_zero_iff_fibre hg hd.1 hd.2).mpr hh

end Crossing.Contact
end
