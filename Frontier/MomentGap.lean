module

public import Frontier.MomentSplice
public import Frontier.BudgetSequence

@[expose] public section

/-! Recover the full comparison gap by bounded competitors. All costs use
the given mass. No finiteness of the potential integral on E is required. -/
open Set Filter MeasureTheory Metric
open scoped Topology ENNReal
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K E A C D : Set (Model.X n)} {g : Model.X n → ℝ}
    {ε L v b : ℝ}

theorem Replacement.gap_le (h : Replacement (fun x => ‖x‖) E A C D ε)
    (hg : ConvexOn ℝ univ g) (hk : IsCompact K) (hL : 0 ≤ L)
    (hl : ∀ x ∈ K, ‖gradient g x‖ ≤ L)
    (he : Model.adm v E) (hv : volume E = volume K) (hi : IntegrableOn id E) :
    Model.gap g K (A ∪ D) ≤ Model.gap g K E + ε + 2*L * ∫ y in C, ‖y‖ := by
  have hj : IntegrableOn id (A ∪ D) :=
    (continuous_id.continuousOn.integrableOn_compact h.bound.isCompact_closure).mono_set
      subset_closure
  have hm := (h.adm he).2.2.trans (he.2.2.symm.trans hv)
  apply (gap_le_iff_forall_couplings hg hk h.finite.1 hm hj).mpr
  intro π hπ
  obtain ⟨ν,hν,hbound⟩ :=
    h.linearCost_le hg hk hL hl he.2.1.1 (he.2.2.trans_ne ENNReal.ofReal_ne_top) hi hπ
  have hu := (gap_le_iff_forall_couplings hg hk he.2.1.1 hv hi).mp le_rfl ν hν
  linarith only [hu,h.perimeter,hbound]

theorem outsideNorm_tendsto (he : MeasurableSet E) (hv : volume E ≠ ⊤)
    (hi : IntegrableOn id E) :
    Tendsto (fun R : ℝ => ∫ y in E \ closedBall 0 R, ‖y‖) atTop (𝓝 0) := by
  have ht : Tendsto (fun R : ℝ => volume.restrict E (E \ closedBall 0 R)) atTop (𝓝 0) := by
    refine (outside_volume_tendsto he hv 0).congr' (Eventually.of_forall fun R => ?_)
    change volume (E \ closedBall 0 R) = volume.restrict E (E \ closedBall 0 R)
    rw [Measure.restrict_apply (he.diff measurableSet_closedBall),inter_eq_left.mpr sdiff_subset]
  refine (hi.norm.tendsto_setIntegral_nhds_zero ht).congr' (Eventually.of_forall fun R => ?_)
  rw [Measure.restrict_restrict (he.diff measurableSet_closedBall),
    inter_eq_left.mpr sdiff_subset]
  rfl

theorem exists_moment_replacement (hn : 2 ≤ n)
    (hg : ConvexOn ℝ univ g) (hk : IsCompact K)
    (he : Model.adm v E) (hv : volume E = volume K) (hi : IntegrableOn id E)
    (hε : 0 < ε) (T : ℝ) :
    ∃ R : ℝ, T < R ∧ ∃ D : Set (Model.X n),
      Replacement (fun x => ‖x‖) E (E ∩ closedBall 0 R) (E \ closedBall 0 R) D ε ∧
      Model.gap g K ((E ∩ closedBall 0 R) ∪ D) < Model.gap g K E + 2*ε := by
  have hfin := he.2.2.trans_ne ENNReal.ofReal_ne_top
  obtain ⟨L,hL,hl⟩ := convex_gradient_bounded_on_compact hg hk
  have ht := (outsideNorm_tendsto he.2.1.1 hfin hi).const_mul (2*L)
  rw [mul_zero] at ht
  obtain ⟨B,hB⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds hε))
  obtain ⟨R,hR,D,h⟩ := exists_bounded_replacement hn (norm_potential n) he.2.1 hfin hε (max T B)
  obtain ⟨ht',hb⟩ := max_lt_iff.mp hR
  refine ⟨R,ht',D,h,(h.gap_le hg hk hL hl he hv hi).trans_lt ?_⟩
  have htail : 2*L * (∫ y in E \ closedBall 0 R, ‖y‖) < ε := hB R hb.le
  linarith only [htail]

end Crossing.Contact
end
