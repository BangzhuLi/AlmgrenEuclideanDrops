module

public import Frontier.WeakApproximation
public import Frontier.InteriorCenter
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section
open Set MeasureTheory MeasureTheory.Measure Filter Metric
open scoped Topology ENNReal ContDiff
noncomputable section
namespace Crossing.Contact


variable {n : ℕ} {E U V : Set (Model.X n)} {Z : Model.X n → Model.X n}
    {e f : Model.X n → ℝ} {b d D B r : ℝ} {v w : Model.X n}


/-- Localize a weak test to a bounded representative. -/
theorem QuadraticWeakTest.indicator (h : QuadraticWeakTest U Z d) :
    QuadraticWeakTest U (U.indicator Z) d := by
  intro f hf hc ht h1 v w hv hw
  have heq (y) : fderiv ℝ f y v * inner ℝ (U.indicator Z y) w =
      fderiv ℝ f y v * inner ℝ (Z y) w := by
    by_cases hy : y ∈ U
    · rw [indicator_of_mem hy]
    · have hn : y ∉ tsupport f := fun h => hy (ht h)
      rw [fderiv_of_notMem_tsupport ℝ hn,_root_.zero_apply,zero_mul,zero_mul]
  simp_rw [heq]
  exact h f hf hc ht h1 v w hv hw

/-- The quadratic weak estimate for the zero extension yields the
interior square budget. The field is bounded only on U ∩ E. -/
theorem quadraticWeakTest_collar_center {X : Model.X n → Model.X n} {R : ℝ}
    (h : QuadraticWeakTest U (E.indicator (fun y => y-X y)) d)
    (hu : IsOpen U) (hh : closure V ⊆ U)
    (hm : MeasurableSet V) (hb : Bornology.IsBounded V) (hv : Convex ℝ V)
    (hpos : volume V ≠ 0)
    (hR : 0 ≤ R) (hB : 0 ≤ B) (hr : ∀ x ∈ V, ‖x‖ ≤ R)
    (he : MeasurableSet E) (hx : Measurable X)
    (hbound : ∀ y ∈ U ∩ E, ‖y-X y‖ ≤ B) :
    ∃ u : Model.X n, ‖u‖ ≤ B ∧
      IntegrableOn (fun y => ‖y-X y-u‖^2) (V ∩ E) volume ∧
      (∫ y in V ∩ E, ‖y-X y-u‖^2) ≤
        (8 * mixedPoincareConstant n R B * weakMixedFactor n) * d := by
  let F := E.indicator (fun y => y-X y)
  let Z := U.indicator F
  have hz : Measurable Z := ((measurable_id.sub hx).indicator he).indicator hu.measurableSet
  have hZ (x) : ‖Z x‖ ≤ B := by
    unfold Z F
    by_cases hU : x ∈ U
    · rw [indicator_of_mem hU]
      by_cases hE : x ∈ E
      · rw [indicator_of_mem hE]
        exact hbound x ⟨hU,hE⟩
      · rw [indicator_of_notMem hE,norm_zero]; exact hB
    · rw [indicator_of_notMem hU,norm_zero]; exact hB
  obtain ⟨W,hw,hwB,hcost,hlim⟩ := h.indicator.approx hu hh hb hm hz hZ
  have hlim' : ∀ᵐ x ∂volume.restrict V, Tendsto (fun j => W j x) atTop (𝓝 (F x)) := by
    filter_upwards [ae_restrict_of_ae hlim,ae_restrict_mem hm] with x hx' hxV
    have hU : x ∈ U := hh (subset_closure hxV)
    rwa [indicator_of_mem hU] at hx'
  have hei (j) : IntegrableOn (mixedSlope (W j)) V volume :=
    ((mixedSlope_continuous ((hw j).of_le (by norm_num))).continuousOn.integrableOn_compact
      hb.isCompact_closure).mono_set subset_closure
  have hle (j) : ∀ᵐ x ∂volume.restrict V, ‖fderiv ℝ (W j) x‖ ≤
      (1:ℝ) * (Real.sqrt (mixedSlope (W j) x) + mixedSlope (W j) x) + 0 := by
    refine Eventually.of_forall fun x => ?_
    rw [one_mul,add_zero]
    unfold mixedSlope
    rcases le_total (‖fderiv ℝ (W j) x‖^2) ‖fderiv ℝ (W j) x‖ with h | h
    · rw [min_eq_left h,Real.sqrt_sq (norm_nonneg _)]
      exact le_add_of_nonneg_right (sq_nonneg _)
    · rw [min_eq_right h]
      exact le_add_of_nonneg_left (Real.sqrt_nonneg _)
  have hfin : volume V ≠ ⊤ :=
    ((measure_mono subset_closure).trans_lt hb.isCompact_closure.measure_lt_top).ne
  obtain ⟨u,hu',hi,hc⟩ := exists_collar_center_of_density_approx
    (X := X) (W := W) (e := fun j => mixedSlope (W j)) (s := fun _ _ => 0)
    (δ := d) (C := weakMixedFactor n) (D := 1) (S := 0) (ε := fun _ => 0)
    he hm hb hv hpos hR hB hr (fun j => (hw j).of_le (by norm_num))
    (fun j x _ => hwB j x) zero_le_one hei (fun _ => integrableOn_const hfin)
    (fun j => Eventually.of_forall (mixedSlope_nonneg (W j)))
    (fun _ => Eventually.of_forall fun _ => le_rfl) hle
    (fun j => by simpa only [add_zero] using hcost j)
    (fun j => by simp) tendsto_const_nhds hlim'
  refine ⟨u,hu',hi,hc.trans_eq ?_⟩
  ring


end Crossing.Contact
end
