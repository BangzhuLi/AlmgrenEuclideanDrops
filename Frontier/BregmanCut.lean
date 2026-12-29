module

public import Frontier.TruncateFill
public import Frontier.CostTail
public import Frontier.SpliceBound

@[expose] public section

/-! Simultaneous approximation of energy and Bregman transport. -/
open Set Filter MeasureTheory Metric
open MeasureTheory.Measure
open scoped Topology ContDiff NNReal ENNReal Pointwise
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K : Set (Model.X n)} {p u x : Model.X n} {r t b : ℝ}
variable {g : Model.X n → ℝ} {v a : ℝ}

variable {E A C D : Set (Model.X n)} {q : Model.X n} {ε R ρ : ℝ}

/-- Both required inequalities hold for the same bounded set, with no
normalization of transport mass. -/
theorem exists_bounded_competitor (hn : 2 ≤ n) (hg : Model.potential g)
    (hk : IsCompact K) (he : Model.adm v E) (hi : IntegrableOn g E)
    (hε : 0 < ε) :
    ∃ F : Set (Model.X n), Bornology.IsBounded F ∧ Model.adm v F ∧
      Model.energy g F ≤ Model.energy g E + (ε : EReal) ∧
      Model.bregman g K E ≤ Model.bregman g K F + ENNReal.ofReal ε := by
  have hv : volume E ≠ ⊤ := he.2.2.trans_ne ENNReal.ofReal_ne_top
  obtain ⟨f,hf,hfin,hb⟩ := exists_bregman_majorant hg hk hv hi
  obtain ⟨T,hT⟩ := eventually_atTop.1
    ((outside_cost_tendsto he.2.1.1 hv hfin 0).eventually
      (gt_mem_nhds (ENNReal.ofReal_pos.mpr hε)))
  obtain ⟨R,hR,D,h⟩ := exists_bounded_replacement hn hg he.2.1 hv hε T
  refine ⟨_,h.bound,h.adm he,h.energy_le hg he.2.1 hv hi,?_⟩
  exact (h.bregman_le hk.measurableSet hf hb).trans
    (add_le_add le_rfl (hT R hR.le).le)

/-- Work with finite real energies only on the right side. This also
covers an initially infinite transport infimum. -/
theorem ereal_le_of_arbitrarily_small_error {a : EReal} {c : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → a ≤ (c : EReal) + (ε : EReal) + (ε : EReal)) :
    a ≤ (c : EReal) := by
  have hi : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have ht : Tendsto (fun ε : ℝ => c + ε + ε) (𝓝[>] 0) (𝓝 c) := by
    simpa only [add_zero] using (hi.const_add c).add hi
  refine ge_of_tendsto (EReal.tendsto_coe.mpr ht) ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  simpa only [EReal.coe_add] using h ε hε

end Crossing.Contact
end
