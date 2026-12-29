module

public import Frontier.WeakMollLimit
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section
open Set MeasureTheory MeasureTheory.Measure Filter Metric
open scoped Topology ENNReal ContDiff
noncomputable section
namespace Crossing.Contact


variable {n : ℕ} {E U V : Set (Model.X n)} {Z : Model.X n → Model.X n}
    {e f : Model.X n → ℝ} {b d D B r : ℝ} {v w : Model.X n}


/-- A local weak test produces a uniformly bounded smooth family
with a scale-independent mixed derivative cost on every smaller set. -/
theorem QuadraticWeakTest.approx (h : QuadraticWeakTest U Z d)
    (hu : IsOpen U) (hh : closure V ⊆ U)
    (hb : Bornology.IsBounded V) (hm : MeasurableSet V)
    (hz : Measurable Z) (hB : ∀ x, ‖Z x‖ ≤ B) :
    ∃ W : ℕ → Model.X n → Model.X n, (∀ j, ContDiff ℝ 2 (W j)) ∧
      (∀ j x, ‖W j x‖ ≤ B) ∧
      (∀ j, (∫ x in V, mixedSlope (W j) x) ≤ weakMixedFactor n * d) ∧
      ∀ᵐ x ∂volume, Tendsto (fun j => W j x) atTop (𝓝 (Z x)) := by
  obtain ⟨D,hD,hVD,hDU,hDc⟩ := exists_open_between_and_isCompact_closure
    hb.isCompact_closure hu hh
  obtain ⟨A,hA,hVA,hAD,hAc⟩ := exists_open_between_and_isCompact_closure
    hb.isCompact_closure hD hVD
  obtain ⟨χ,hχ,hχb,hχs,hχe⟩ := exists_contDiff_support_eq_eq_one_iff
    (n := 1) hA isClosed_closure hVA
  have hχ' : tsupport χ = closure A := by unfold tsupport; rw [hχs]
  have hχc : HasCompactSupport χ := by rw [HasCompactSupport,hχ']; exact hAc
  have hχD : tsupport χ ⊆ D := hχ' ▸ hAD
  obtain ⟨τ,hτ,hth⟩ := hDc.exists_thickening_subset_open hu hDU
  obtain ⟨p,hp,hs,hn,hp1⟩ := exists_unit_kernel (volume : Measure (Model.X n))
  have hpc : HasCompactSupport p := HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall 0 1) (hs.trans ball_subset_closedBall)
  have hi := hp.continuous.integrable_of_hasCompactSupport (μ := volume) hpc
  let ρ := fun j : ℕ => τ * (1 / ((j:ℝ)+1))
  have hr (j) : 0 < ρ j := by unfold ρ; positivity
  have hr' (j) : ρ j ≤ τ := mul_le_of_le_one_right hτ.le
    (by rw [div_le_iff₀ (by positivity),one_mul]; simp)
  have ht : Tendsto ρ atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall hr⟩
    simpa only [mul_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul τ
  let W := fun j => Crossing.Contact.moll volume p Z (ρ j)
  have hw (j) : ContDiff ℝ 2 (W j) := moll_contDiff_bdd hz hB hp hs (hr j)
  refine ⟨W,hw,fun j => norm_bounded_moll hB hi hn hp1 _,
    ?_,bounded_moll_tendsto_ae hz hB hp.continuous hn hp1 hs hr ht⟩
  intro j
  have hw' : QuadraticWeakTest D (W j) d := by
    refine h.moll hz hB hi hn hp1 ?_
    intro z hz' y hy
    refine hth (mem_thickening_iff.mpr ⟨y,subset_closure hy,?_⟩)
    rw [dist_eq_norm,sub_right_comm,sub_self,zero_sub,norm_neg,norm_smul,
      Real.norm_of_nonneg (hr j).le]
    exact (mul_lt_of_lt_one_right (hr j) (mem_ball_zero_iff.mp (hs hz'))).trans_le (hr' j)
  exact weak_mixedSlope_budget hw' (hw j) hχ hχc hχD
    (fun x => hχb (mem_range_self x)) (fun x hx => (hχe x).mp (subset_closure hx)) hb hm


end Crossing.Contact
end
