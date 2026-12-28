import Frontier.InverseLimit
import Frontier.BallSelection
import Frontier.BallCut

/-! Paper I §4, inverse perimeter test. The cut is chosen without
any bound on the values of the underlying convex gradients. -/
open Set Filter Metric MeasureTheory MeasureTheory.Measure
open scoped Topology ENNReal NNReal
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {E : Set (Model.X n)}

/-- A bounded-domain perimeter estimate for a nonnegative density
passes to each finite-volume target by choosing good shells. -/
theorem finite_volume_perimeter_exhaustion (hn : 1 ≤ n)
    (he : Model.finitePerimeter E) (hv : volume E ≠ ⊤) {H : Model.X n → ℝ}
    (hb : ∀ A ⊆ E, Bornology.IsBounded A → Model.finitePerimeter A →
      IntegrableOn H A volume ∧ (∀ᵐ y ∂volume.restrict A, 0 ≤ H y) ∧
      (∫ y in A, H y) ≤ (Model.perimeter A).toReal) :
    IntegrableOn H E volume ∧ (∀ᵐ y ∂volume.restrict E, 0 ≤ H y) ∧
      (∫ y in E, H y) ≤ (Model.perimeter E).toReal := by
  let η := fun j : ℕ => 1 / ((j : ℝ) + 1)
  have hη (j : ℕ) : 0 < η j := by unfold η; positivity
  choose R h₀ hR hr hpos hdiff using fun j : ℕ =>
    exists_small_ball_shell hn he.1 (lt_top_iff_ne_top.mpr hv) (hη j) (j:ℝ) 0
  let A := fun j => E ∩ closedBall (0 : Model.X n) (R j)
  have hA j : A j ⊆ E := inter_subset_left
  have hc j := (ballCut (q := 0) he (hr j) (hη j).le
    ⟨h₀ j,hpos j,hdiff j⟩).1
  have hm (j) : MeasurableSet (A j) := (hc j).1.1
  have ha j := hb (A j) (hA j) (isBounded_closedBall.subset inter_subset_right) (hc j).1
  let c := fun j => (Model.perimeter E).toReal + 5 * η j
  have hlim : Tendsto c atTop (𝓝 (Model.perimeter E).toReal) := by
    simpa only [mul_zero,add_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (5:ℝ)).const_add
        (Model.perimeter E).toReal
  refine integral_limit_le_of_nonneg_tendsto (F := fun j => (A j).indicator H)
    ?_ ?_ ?_ hlim ?_
  · intro j
    rw [integrable_indicator_iff (hm j), IntegrableOn, restrict_restrict_of_subset (hA j)]
    exact (ha j).1
  · intro j
    have hh := (ae_restrict_iff' (hm j)).mp (ha j).2.1
    filter_upwards [ae_restrict_of_ae hh] with y hy
    by_cases h : y ∈ A j
    · rw [indicator_of_mem h]
      exact hy h
    · rw [indicator_of_notMem h]
      exact le_rfl
  · intro j
    rw [integral_indicator (hm j), restrict_restrict_of_subset (hA j)]
    exact (ha j).2.2.trans (hc j).2
  · filter_upwards [ae_restrict_mem he.1] with y hy
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ‖y‖)] with j hj
    have h : y ∈ A j := ⟨hy,mem_closedBall_zero_iff.mpr (hj.trans (hR j).le)⟩
    exact (indicator_of_mem h H).symm

/-- The same Hessian limit is allowed for all finite-volume targets,
including unbounded ones. No control of the limiting trace is an input. -/
theorem inverse_perimeter_limit_finite (hn : 1 ≤ n)
    (he : Model.finitePerimeter E) (hv : volume E ≠ ⊤)
    {q : ℕ → Model.X n → Model.X n} {p : Model.X n → Model.X n}
    {U : Model.X n → Model.X n →L[ℝ] Model.X n}
    (hq : ∀ j, ContDiff ℝ 1 (q j))
    (hs : ∀ j, ∀ᵐ y ∂volume.restrict E, (fderiv ℝ (q j) y).toLinearMap.IsSymmetric ∧
      ∀ v, 0 ≤ inner ℝ (fderiv ℝ (q j) y v) v)
    (ht : ∀ᵐ y ∂volume.restrict E, Tendsto (fun j => q j y) atTop (𝓝 (p y)) ∧
      Tendsto (fun j => fderiv ℝ (q j) y) atTop (𝓝 (U y))) :
    IntegrableOn (fun y => inverseCost (p y) (U y)) E volume ∧
    (∀ᵐ y ∂volume.restrict E, 0 ≤ inverseCost (p y) (U y)) ∧
    (∫ y in E, inverseCost (p y) (U y)) ≤ (Model.perimeter E).toReal := by
  refine finite_volume_perimeter_exhaustion hn he hv fun A hA hb hf => ?_
  have hl : volume.restrict A ≤ volume.restrict E := restrict_mono hA le_rfl
  exact inverse_perimeter_limit hb hf hq (fun j => ae_mono hl (hs j)) (ae_mono hl ht)

end Crossing.Contact
end
