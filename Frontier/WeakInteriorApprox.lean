module

public import Frontier.WeakCenter
public import Frontier.AlignedBudget
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section
open Set MeasureTheory MeasureTheory.Measure Filter Metric
open scoped Topology ENNReal ContDiff
noncomputable section
namespace Crossing.Contact


variable {n : ℕ} {E U V : Set (Model.X n)} {Z : Model.X n → Model.X n}
    {e f : Model.X n → ℝ} {b d D B r : ℝ} {v w : Model.X n}


/-- Only local a.e. boundedness is needed. The zero extension is
changed on a null set for the smoothing, not in the conclusion. -/
theorem QuadraticWeakTest.interiorGradientApprox {δ C : ℝ}
    (h : QuadraticWeakTest U Z d) (hd : d ≤ C * δ)
    (hu : IsOpen U) (hh : closure V ⊆ U)
    (hb : Bornology.IsBounded V) (hm : MeasurableSet V)
    (hz : Measurable Z) (hB : 0 ≤ B)
    (hbound : ∀ᵐ y ∂volume, y ∈ U → ‖Z y‖ ≤ B) :
    InteriorGradientApprox V Z B 1 (weakMixedFactor n*C) 0 δ := by
  let S := U ∩ {y | ‖Z y‖ ≤ B}
  let F := S.indicator Z
  have hF : Measurable F :=
    hz.indicator (hu.measurableSet.inter (measurableSet_le hz.norm measurable_const))
  have hF' (y) : ‖F y‖ ≤ B := by
    unfold F
    by_cases hy : y ∈ S
    · rw [indicator_of_mem hy]
      exact hy.2
    · rw [indicator_of_notMem hy,norm_zero]; exact hB
  have heq : F =ᵐ[volume] U.indicator Z := by
    filter_upwards [hbound] with y hy
    unfold F
    by_cases hy' : y ∈ U
    · rw [indicator_of_mem (show y ∈ S from ⟨hy',hy hy'⟩),indicator_of_mem hy']
    · rw [indicator_of_notMem (show y ∉ S from fun h => hy' h.1),indicator_of_notMem hy']
  have ht : QuadraticWeakTest U F d := by
    intro f hf hc hs h1 v w hv hw
    have hfg : (fun y => fderiv ℝ f y v * inner ℝ (F y) w) =ᵐ[volume]
        fun y => fderiv ℝ f y v * inner ℝ (U.indicator Z y) w :=
      heq.mono fun _ hy => by simp only [hy]
    rw [integral_congr_ae hfg]
    exact h.indicator f hf hc hs h1 v w hv hw
  obtain ⟨W,hw,hwB,hcost,hlim⟩ := ht.approx hu hh hb hm hF hF'
  have hfin : volume V ≠ ⊤ :=
    ((measure_mono subset_closure).trans_lt hb.isCompact_closure.measure_lt_top).ne
  have hei (j) : IntegrableOn (mixedSlope (W j)) V volume :=
    ((mixedSlope_continuous ((hw j).of_le (by norm_num))).continuousOn.integrableOn_compact
      hb.isCompact_closure).mono_set subset_closure
  refine ⟨W,fun j => mixedSlope (W j),fun _ _ => 0,fun _ => 0,
    fun j => (hw j).of_le (by norm_num),fun j x _ => hwB j x,hei,
    fun _ => integrableOn_const hfin,
    fun j => Eventually.of_forall (mixedSlope_nonneg (W j)),
    fun _ => Eventually.of_forall fun _ => le_rfl,?_,?_,fun _ => by simp,
    tendsto_const_nhds,?_⟩
  · intro j
    refine Eventually.of_forall fun x => ?_
    rw [one_mul,add_zero]
    simp only [mixedSlope]
    rcases le_total (‖fderiv ℝ (W j) x‖^2) ‖fderiv ℝ (W j) x‖ with h | h
    · rw [min_eq_left h,Real.sqrt_sq (norm_nonneg _)]
      exact le_add_of_nonneg_right (sq_nonneg _)
    · rw [min_eq_right h]
      exact le_add_of_nonneg_left (Real.sqrt_nonneg _)
  · intro j
    rw [add_zero,mul_assoc]
    exact (hcost j).trans (mul_le_mul_of_nonneg_left hd (by unfold weakMixedFactor; positivity))
  · filter_upwards [ae_restrict_of_ae hlim,ae_restrict_of_ae heq,
      ae_restrict_mem hm] with x hx he hV
    rwa [he,indicator_of_mem (hh (subset_closure hV))] at hx

/-- Application to a displacement computed before the recentering by
t. Only a true inverse location bound on almost all aligned pairs is
used for the L∞ control. -/
theorem aligned_interiorGradientApprox_of_weakTest
    {δ C R L : ℝ} {t : Model.X n} {X : Model.X n → Model.X n}
    (h : QuadraticWeakTest U (E.indicator (fun y => y-X (y+t))) d) (hd : d ≤ C * δ)
    (hu : IsOpen U) (hh : closure V ⊆ U)
    (hb : Bornology.IsBounded V) (hm : MeasurableSet V)
    (he : MeasurableSet E) (hx : Measurable X)
    (hR : 0 ≤ R) (hL : 0 ≤ L) (hr : ∀ y ∈ U, ‖y‖ ≤ R)
    (hl : ∀ᵐ y ∂volume.restrict E, ‖X (y+t)‖ ≤ L) :
    InteriorGradientApprox V (E.indicator (fun y => y-X (y+t))) (R+L) 1
      (weakMixedFactor n*C) 0 δ := by
  refine h.interiorGradientApprox hd hu hh hb hm
    ((show Measurable (fun y => y-X (y+t)) by fun_prop).indicator he) (add_nonneg hR hL) ?_
  filter_upwards [(ae_restrict_iff' he).mp hl] with y hy
  intro hU
  by_cases hE : y ∈ E
  · rw [indicator_of_mem hE]
    exact (norm_sub_le _ _).trans (add_le_add (hr y hU) (hy hE))
  · rw [indicator_of_notMem hE,norm_zero]
    exact add_nonneg hR hL


end Crossing.Contact
end
