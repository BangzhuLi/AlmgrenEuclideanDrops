import Frontier.DeficitRefine

/-! The upper bound on the signed plan deficits needs no sign
assumption and no estimate on the inverse transport. -/
open Set Filter MeasureTheory MeasureTheory.Measure
open scoped Topology ENNReal NNReal
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K E D : Set (Model.X n)} {S : ℕ → Set (Model.X n)}
  {π : ℕ → FiniteMeasure (Model.X n × Model.X n)} {f : ℕ → Model.X n → ℝ}
  {g : Model.X n → ℝ} {ε : ℝ}

/-- Every sufficiently late plan deficit lies below Γ plus any prescribed
positive tolerance. The plans need not be optimal or induced by maps. -/
theorem varying_deficit_eventually (hD : IsCompact D) (hk : Model.body K)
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
    (hε : 0 < ε) :
    ∀ᶠ j in atTop, planDeficit (f j) (S j) E (π j).toMeasure ≤ Model.gap g K E + ε := by
  by_contra h
  obtain ⟨θ,hθ,hbad⟩ := frequently_iff_seq_forall.mp (not_eventually.mp h)
  obtain ⟨l,a,hne,_,ha,ht⟩ :=
    varying_deficit_refinement hD hk he hv hi hg hs hsub hd hp hπ hc hθ
  have hb : Model.gap g K E + ε ≤ a :=
    ge_of_tendsto' ht (fun j => (not_le.mp (hbad j)).le)
  exact (ha.trans_lt (lt_add_of_pos_right _ hε)).not_ge hb

/-- The finite cluster supplied by compactness also rules out escape to
minus infinity, so the ordinary real limsup has its intended meaning. -/
theorem varying_deficit_limsup (hD : IsCompact D) (hk : Model.body K)
    (he : Model.finitePerimeter E) (hv : volume E = volume K)
    (hi : IntegrableOn id E) (hg : ConvexOn ℝ univ g)
    (hs : ∀ j, MeasurableSet (S j)) (hsub : ∀ j, S j ⊆ D)
    (hd : Tendsto (fun j => volume (symmDiff (S j) K)) atTop (𝓝 0))
    (hp : Tendsto (fun j => Model.perimeter (S j)) atTop (𝓝 (Model.perimeter K)))
    (hπ : ∀ j, Model.coupling (S j) E (π j))
    (hc : ∀ (l : Filter ℕ) (ν : FiniteMeasure (Model.X n × Model.X n)),
      l.NeBot → l ≤ atTop → Tendsto π l (𝓝 ν) → Model.coupling K E ν →
      Tendsto (fun j => ∫ z, Model.linearCost (f j) z ∂(π j).toMeasure) l
        (𝓝 (∫ z, Model.linearCost g z ∂ν.toMeasure))) :
    limsup (fun j => planDeficit (f j) (S j) E (π j).toMeasure) atTop ≤ Model.gap g K E := by
  obtain ⟨l,a,hne,hl,_,ht⟩ :=
    varying_deficit_refinement hD hk he hv hi hg hs hsub hd hp hπ hc tendsto_id
  have ho : IsCoboundedUnder (· ≤ ·) atTop
      (fun j => planDeficit (f j) (S j) E (π j).toMeasure) :=
    by
      refine IsCoboundedUnder.of_frequently_ge (a := a - 1) ?_
      intro h
      obtain ⟨j,hj,hj'⟩ := ((ht.eventually_const_lt (sub_lt_self a zero_lt_one)).and
        (h.filter_mono hl)).exists
      exact hj' hj.le
  apply le_of_forall_pos_le_add
  intro ε hε
  exact limsup_le_of_le ho (varying_deficit_eventually hD hk he hv hi hg hs hsub hd hp hπ hc hε)

end Crossing.Contact
end
