module

public import Frontier.MomentSequence
public import Frontier.AsymTransfer
public import Frontier.FixedDefect

@[expose] public section

/-! Choose a single bounded approximation at any requested accuracy,
with perimeter control. The limiting body remains fixed. -/
open Set Filter Metric MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K E : Set (Model.X n)} {g : Model.X n → ℝ} {v τ : ℝ}

theorem moment_defect_selection (hn : 2 ≤ n) (hv : 0 < v) (hg : Model.potential g)
    (hm : Model.convexMin g v K) (he : Model.adm v E) (hi : IntegrableOn id E)
    (hτ : 0 < τ) :
    ∃ (S F : Set (Model.X n)) (d : ℝ),
      Model.body S ∧ {z | signedSupport K z ≤ -τ} ⊆ S ∧
      S ⊆ {z | signedSupport K z ≤ τ} ∧ Model.adm v F ∧
      (Model.perimeter F).toReal ≤ (Model.perimeter E).toReal + τ ∧
      Bornology.IsBounded F ∧ DefectRealized S F d ∧
      0 ≤ d ∧ d ≤ Model.gap g K E + 3*τ ∧
      volume.real (symmDiff F E) < τ := by
  obtain ⟨η,R,P,S,f,_,_,hp,hj,_,hl⟩ := moment_defect_sequence hn hv hg hm he hi hτ 0
  have hlim := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hl
  rw [ENNReal.toReal_zero] at hlim
  obtain ⟨j,hj'⟩ := (hlim.eventually (gt_mem_nhds hτ)).exists
  obtain ⟨_,hsmall,_,hs,_,hlo,hhi,hdef,hf⟩ := hj j
  refine ⟨S j,_,f j,hs,?_,?_,(hp j).adm he,?_,(hp j).bound,hdef,realized_nonneg hdef,?_,hj'⟩
  · exact fun z hz => hlo (le_trans hz (neg_le_neg hsmall.le))
  · exact fun z hz => le_trans (hhi hz) hsmall.le
  · exact (hp j).perimeter.trans (add_le_add le_rfl hsmall.le)
  · linarith only [hf,hsmall]

theorem asymmetry_le_shifted_volume (hk : Model.body K) (he : MeasurableSet E) (t : Model.X n) :
    Model.asymmetry K E ≤ volume.real (symmDiff ((fun x => x + -t) '' E) K) := by
  refine (asymmetry_le_shift K E t).trans_eq ?_
  have hm := (MeasurableEquiv.addRight t).measurableEmbedding.measurableSet_image' hk.1.measurableSet
  have h := volume_translated (he.symmDiff hm) (-t)
  change volume ((fun x => x + -t) '' symmDiff E ((fun x => x + t) '' K)) =
      volume (symmDiff E ((fun x => x + t) '' K)) at h
  rw [image_symmDiff (show Function.Injective (fun x : Model.X n => x + -t)
    from fun _ _ e => add_right_cancel e), image_image] at h
  simp only [add_neg_cancel_right,image_id'] at h
  exact congrArg ENNReal.toReal h.symm

end Crossing.Contact
end
