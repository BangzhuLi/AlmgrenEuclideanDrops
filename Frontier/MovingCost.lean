module

public import Frontier.MovingPlans

@[expose] public section

/-! Passing moving marginals and the common cost through a weak limit. -/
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

theorem coupling_moving_limit [l.NeBot] (hD : IsCompact D) (hk : IsCompact K)
    (he : Bornology.IsBounded E) (hs : ∀ j, MeasurableSet (S j)) (hsub : ∀ j, S j ⊆ D)
    (hae : ∀ᵐ x ∂volume, ∀ᶠ j in atTop, x ∈ S j ↔ x ∈ K)
    (hπ : ∀ j, Model.coupling (S j) E (π j)) (hl : l ≤ atTop)
    (ht : Tendsto π l (𝓝 ν)) : Model.coupling K E ν := by
  let μ : FiniteMeasure (Model.X n) :=
    ⟨volume.restrict K, ⟨by rw [restrict_apply_univ]; exact hk.measure_lt_top⟩⟩
  let ξ : FiniteMeasure (Model.X n) :=
    ⟨volume.restrict E, ⟨by rw [restrict_apply_univ]; exact he.measure_lt_top⟩⟩
  have ht₁ : Tendsto (fun j => (π j).map Prod.fst) l (𝓝 (ν.map Prod.fst)) :=
    ((FiniteMeasure.continuous_map continuous_fst).tendsto ν).comp ht
  have ht₂ : Tendsto (fun j => (π j).map Prod.snd) l (𝓝 (ν.map Prod.snd)) :=
    ((FiniteMeasure.continuous_map continuous_snd).tendsto ν).comp ht
  have h₁ : ν.map Prod.fst = μ := by
    apply FiniteMeasure.ext_of_forall_integral_eq
    intro f
    refine tendsto_nhds_unique_of_eventuallyEq
      (FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp ht₁ f)
      ((restricted_volume_test_limit hD hk.measurableSet hs hsub hae f.continuous).mono_left hl)
      (Eventually.of_forall fun j => ?_)
    change (∫ x, f x ∂(π j).toMeasure.map Prod.fst) = _
    rw [(hπ j).2.1]
  have h₂ : ν.map Prod.snd = ξ :=
    tendsto_nhds_unique_of_eventuallyEq ht₂ tendsto_const_nhds
      (Eventually.of_forall fun j => FiniteMeasure.toMeasure_injective (hπ j).2.2)
  exact ⟨ν.2, congrArg FiniteMeasure.toMeasure h₁, congrArg FiniteMeasure.toMeasure h₂⟩

theorem moving_cost_limit (hD : IsCompact D) (hk : MeasurableSet K) (hkD : K ⊆ D)
    (he : Bornology.IsBounded E) (hE : MeasurableSet E)
    (hs : ∀ j, MeasurableSet (S j)) (hsub : ∀ j, S j ⊆ D)
    (hπ : ∀ j, Model.coupling (S j) E (π j)) (hν : Model.coupling K E ν)
    (ht : Tendsto π l (𝓝 ν)) {c : Model.X n × Model.X n → ℝ} (hc : Continuous c) :
    Tendsto (fun j => ∫ z, c z ∂(π j).toMeasure) l (𝓝 (∫ z, c z ∂ν.toMeasure)) := by
  obtain ⟨C,hB⟩ := (hD.prod he.isCompact_closure).exists_bound_of_continuousOn hc.continuousOn
  let d := fun z => max (-|C|) (min (c z) |C|)
  have hdc : Continuous d := continuous_const.max (hc.min continuous_const)
  have hdb (z) : ‖d z‖ ≤ |C| := by
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨le_max_left _ _, max_le (neg_le_self (abs_nonneg C)) (min_le_right _ _)⟩
  let b := BoundedContinuousFunction.ofNormedAddCommGroup d hdc |C| hdb
  have heq {A : Set (Model.X n)} (ha : MeasurableSet A) (hAD : A ⊆ D)
      {ρ : Measure (Model.X n × Model.X n)} (hρ : Model.coupling A E ρ) :
      (∫ z, c z ∂ρ) = ∫ z, b z ∂ρ := by
    apply integral_congr_ae
    filter_upwards [coupling_ae_product ha hE hρ] with z hz
    have hz' := hB z ⟨hAD hz.1, subset_closure hz.2⟩
    rw [Real.norm_eq_abs] at hz'
    obtain ⟨h₁,h₂⟩ := abs_le.mp (hz'.trans (le_abs_self C))
    change c z = max (-|C|) (min (c z) |C|)
    rw [min_eq_left h₂, max_eq_right h₁]
  rw [heq hk hkD hν]
  exact (FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp ht b).congr'
    (Eventually.of_forall fun j => (heq (hs j) (hsub j) (hπ j)).symm)

end Crossing.Contact
end
