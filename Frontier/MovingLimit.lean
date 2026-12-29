module

public import Frontier.MovingCost
public import Frontier.BodyPerimeter

@[expose] public section

/-! Lower semicontinuity for a moving transport comparison. -/
open Set Filter MeasureTheory Metric
open MeasureTheory.Measure
open scoped Topology ContDiff NNReal ENNReal Pointwise
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K : Set (Model.X n)} {p u x : Model.X n} {r t b : ℝ}
variable {g : Model.X n → ℝ} {v a : ℝ}

variable {E D : Set (Model.X n)} {S : ℕ → Set (Model.X n)}
  {π : ℕ → FiniteMeasure (Model.X n × Model.X n)}
  {ν : FiniteMeasure (Model.X n × Model.X n)} {l : Filter ℕ}

/-- Retain the same limiting plan for every continuous test cost. Only
pointwise convergence of the error for each fixed test is required. -/
theorem varying_comparison [l.NeBot] (hD : IsCompact D) (hk : IsCompact K) (hkD : K ⊆ D)
    (he : Bornology.IsBounded E) (hE : MeasurableSet E)
    (hs : ∀ j, Model.body (S j)) (hsub : ∀ j, S j ⊆ D)
    (hae : ∀ᵐ x ∂volume, ∀ᶠ j in atTop, x ∈ S j ↔ x ∈ K)
    (hπ : ∀ j, Model.coupling (S j) E (π j)) (hν : Model.coupling K E ν)
    (hl : l ≤ atTop) (ht : Tendsto π l (𝓝 ν))
    {c : Model.X n × Model.X n → ℝ} (hc : Continuous c)
    {d : ℕ → ℝ} (hd : Tendsto d atTop (𝓝 0))
    (hbd : ∀ j, (Model.perimeter (S j)).toReal ≤ b + (∫ z, c z ∂(π j).toMeasure) + d j) :
    (Model.perimeter K).toReal - b ≤ ∫ z, c z ∂ν.toMeasure := by
  have hmeas := fun j => (hs j).1.measurableSet
  have hi := moving_cost_limit hD hk.measurableSet hkD he hE hmeas hsub hπ hν ht hc
  let f := fun j => b + (∫ z, c z ∂(π j).toMeasure) + d j
  have hlim : Tendsto f l (𝓝 (b + ∫ z, c z ∂ν.toMeasure)) := by
    simpa only [add_zero] using (hi.const_add b).add (hd.mono_left hl)
  have h0 := ge_of_tendsto' hlim (fun j => ENNReal.toReal_nonneg.trans (hbd j))
  rw [sub_le_iff_le_add']
  apply ENNReal.toReal_le_of_le_ofReal h0
  calc
    Model.perimeter K ≤ liminf (fun j => Model.perimeter (S j)) atTop :=
      perimeter_le_liminf_of_ae hk.measurableSet hmeas hae
    _ ≤ liminf (fun j => Model.perimeter (S j)) l := liminf_le_liminf_of_le hl
    _ ≤ liminf (fun j => ENNReal.ofReal (f j)) l := by
      refine liminf_le_liminf (Eventually.of_forall fun j => ?_)
      exact (ENNReal.ofReal_toReal (body_perimeter_lt_top (hs j)).ne).symm.le.trans
        (ENNReal.ofReal_le_ofReal (hbd j))
    _ = _ := ((ENNReal.continuous_ofReal.tendsto _).comp hlim).liminf_eq

end Crossing.Contact
end
