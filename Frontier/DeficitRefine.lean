import Frontier.VaryingMarginal
import Frontier.GapIdentity
import Frontier.BodyPerimeter

/-! Paper I Proposition 6.1. The linear contribution of arbitrary
finite plans is tested at the weak limit, before maximizing. -/
open Set Filter MeasureTheory MeasureTheory.Measure
open scoped Topology ENNReal NNReal
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K E D : Set (Model.X n)} {S : ℕ → Set (Model.X n)}
  {π : ℕ → FiniteMeasure (Model.X n × Model.X n)} {f : ℕ → Model.X n → ℝ}
  {g : Model.X n → ℝ} {ε : ℝ}

/-- Plan version of the signed expression D. There is no assertion of
nonnegativity for an arbitrary plan. -/
def planDeficit (g : Model.X n → ℝ) (K E : Set (Model.X n))
    (ρ : Measure (Model.X n × Model.X n)) : ℝ :=
  (Model.perimeter E).toReal - (Model.perimeter K).toReal +
    (∫ z, Model.linearCost g z ∂ρ)

/-- Every reindexing tending to infinity has a refinement realizing a
finite plan value bounded by the limiting supremal remainder. -/
theorem varying_deficit_refinement (hD : IsCompact D) (hk : Model.body K)
    (he : Model.finitePerimeter E) (hv : volume E = volume K)
    (hi : IntegrableOn id E) (hg : ConvexOn ℝ univ g)
    (hs : ∀ j, MeasurableSet (S j)) (hsub : ∀ j, S j ⊆ D)
    (hd : Tendsto (fun j => volume (symmDiff (S j) K)) atTop (𝓝 0))
    (hp : Tendsto (fun j => Model.perimeter (S j)) atTop (𝓝 (Model.perimeter K)))
    (hπ : ∀ j, Model.coupling (S j) E (π j))
    (hc : ∀ (l : Filter ℕ) (ν : FiniteMeasure (Model.X n × Model.X n)),
      l.NeBot → l ≤ atTop → Tendsto π l (𝓝 ν) → Model.coupling K E ν →
      Tendsto (fun j => ∫ z, Model.linearCost (f j) z ∂(π j).toMeasure) l
        (𝓝 (∫ z, Model.linearCost g z ∂ν.toMeasure)))
    {θ : ℕ → ℕ} (hθ : Tendsto θ atTop atTop) :
    ∃ (l : Filter ℕ) (a : ℝ), l.NeBot ∧ l ≤ atTop ∧ a ≤ Model.gap g K E ∧
      Tendsto (fun j => planDeficit (f (θ j)) (S (θ j)) E (π (θ j)).toMeasure) l (𝓝 a) := by
  obtain ⟨l,ν,hne,hl,ht,hν⟩ := varying_plans_cluster
    (π := π ∘ θ) (S := S ∘ θ) hD hk.1.measurableSet (fun j => hs (θ j))
    (fun j => hsub (θ j)) (hd.comp hθ) (fun j => hπ (θ j))
  have hlim := hc (Filter.map θ l) ν inferInstance (hθ.mono_left hl)
    (tendsto_map'_iff.mpr ht) hν
  have hlin : Tendsto (fun j => ∫ z, Model.linearCost (f (θ j)) z ∂(π (θ j)).toMeasure)
      l (𝓝 (∫ z, Model.linearCost g z ∂ν.toMeasure)) := tendsto_map'_iff.mp hlim
  have hper := ((ENNReal.tendsto_toReal (body_perimeter_lt_top hk).ne).comp hp).comp
    (hθ.mono_left hl)
  refine ⟨l,planDeficit g K E ν.toMeasure,hne,hl,?_,?_⟩
  · exact (gap_le_iff_forall_couplings hg hk.1 he.1 hv hi).mp le_rfl ν.toMeasure hν
  · exact (hper.const_sub (Model.perimeter E).toReal).add hlin

end Crossing.Contact
end
