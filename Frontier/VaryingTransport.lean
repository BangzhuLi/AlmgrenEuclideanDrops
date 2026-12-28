import Frontier.PlanCostLimit
import Frontier.GradientLocalLimit
import Frontier.GraphDeficit

/-! Fixed-target passage for arbitrary couplings. No structure theorem
for minimizers or plan optimality is required. -/
open Set MeasureTheory Filter Metric
open scoped Topology ENNReal
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K E : Set (Model.X n)} {S : ℕ → Set (Model.X n)}
    {R : ℝ} {f : ℕ → Model.X n → ℝ} {g : Model.X n → ℝ}
    {π : ℕ → FiniteMeasure (Model.X n × Model.X n)}

theorem varying_transport_cost
    (hR : 0 ≤ R)
    (hk : IsCompact K) (hb : K ⊆ closedBall 0 R)
    (hs : ∀ j, IsCompact (S j)) (hsub : ∀ j, S j ⊆ closedBall 0 R)
    (he : MeasurableSet E) (hi : IntegrableOn id E)
    (hg : ConvexOn ℝ univ g) (hf : ∀ j, ConvexOn ℝ univ (f j))
    (hc : ∀ j, ContDiff ℝ 2 (f j))
    (hu : ∀ r, TendstoUniformlyOn f g atTop (closedBall 0 r))
    (hπ : ∀ j, Model.coupling (S j) E (π j))
    (l : Filter ℕ) (ν : FiniteMeasure (Model.X n × Model.X n))
    (hl : l ≤ atTop) (ht : Tendsto π l (𝓝 ν)) (hν : Model.coupling K E ν) :
    Tendsto (fun j => ∫ z, Model.linearCost (f j) z ∂(π j).toMeasure)
      l (𝓝 (∫ z, Model.linearCost g z ∂ν.toMeasure)) := by
  obtain ⟨L,hL,h₀,h₁⟩ := convex_family_gradient_bound hg hf hu R
  exact varying_linear_cost_limit hR hL hk hb hs hsub he hi hg hf hc
    h₀ h₁ (convex_family_gradient_L1 hg hf hc hu R) hπ hν hl ht

theorem varying_transport_limit
    (hR : 0 ≤ R)
    (hk : Model.body K) (hb : K ⊆ closedBall 0 R)
    (hs : ∀ j, IsCompact (S j)) (hsub : ∀ j, S j ⊆ closedBall 0 R)
    (hd : Tendsto (fun j => volume (symmDiff (S j) K)) atTop (𝓝 0))
    (hp : Tendsto (fun j => Model.perimeter (S j)) atTop (𝓝 (Model.perimeter K)))
    (he : Model.finitePerimeter E) (hv : volume E = volume K) (hi : IntegrableOn id E)
    (hg : ConvexOn ℝ univ g) (hf : ∀ j, ConvexOn ℝ univ (f j))
    (hc : ∀ j, ContDiff ℝ 2 (f j))
    (hu : ∀ r, TendstoUniformlyOn f g atTop (closedBall 0 r))
    (hπ : ∀ j, Model.coupling (S j) E (π j)) :
    IsTightMeasureSet (Set.range fun j => (π j).toMeasure) ∧
    (∀ (l : Filter ℕ) (ν : FiniteMeasure (Model.X n × Model.X n)),
      l.NeBot → l ≤ atTop → Tendsto π l (𝓝 ν) →
      Model.coupling K E ν ∧
      Tendsto (fun j => ∫ z, Model.linearCost (f j) z ∂(π j).toMeasure) l
        (𝓝 (∫ z, Model.linearCost g z ∂ν.toMeasure))) ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
      planDeficit (f j) (S j) E (π j).toMeasure ≤ Model.gap g K E + ε) ∧
    limsup (fun j => planDeficit (f j) (S j) E (π j).toMeasure) atTop ≤ Model.gap g K E := by
  have hD := isCompact_closedBall (0 : Model.X n) R
  have hm := fun j => (hs j).measurableSet
  have ha := varying_transport_cost hR hk.1 hb hs hsub he.1 hi hg hf hc hu hπ
  refine ⟨varying_plans_tight hD hsub hπ, ?_, ?_, ?_⟩
  · intro l ν hne hl ht
    have hν := varying_plans_limit hk.1.measurableSet hm hd hπ hl ht
    exact ⟨hν,ha l ν hl ht hν⟩
  · intro ε hε
    exact varying_deficit_eventually hD hk he hv hi hg hm hsub hd hp hπ
      (fun l ν _ => ha l ν) hε
  · exact varying_deficit_limsup hD hk he hv hi hg hm hsub hd hp hπ (fun l ν _ => ha l ν)

end Crossing.Contact
end
