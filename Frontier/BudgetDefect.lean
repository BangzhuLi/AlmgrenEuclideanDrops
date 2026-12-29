module

public import Frontier.SmallDefect
public import Frontier.AllPlansUpper
public import Frontier.GlobalBregman

@[expose] public section

/-! Transport losses under an arbitrary finite upper budget on the energy remainder. -/
open Set Filter MeasureTheory Metric
open MeasureTheory.Measure
open scoped Topology ContDiff NNReal ENNReal Pointwise
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K : Set (Model.X n)} {p u x : Model.X n} {r t b : ℝ}
variable {g : Model.X n → ℝ} {v a : ℝ}

variable {E A C D : Set (Model.X n)} {q : Model.X n} {ε R ρ : ℝ}

/-- Retain the graph, the collar of the moving source, and the precise
replacement of the target. No boundedness assumption on E. -/
theorem budget_small_defect (hn : 2 ≤ n) (hv : 0 < v) (hg : Model.potential g)
    (hm : Model.convexMin g v K) (he : Model.adm v E) (hfin : Model.energy g E < ⊤)
    {c : ℝ} (hbudget : Model.energy g E ≤ Model.energy g K + (Model.bregman g K E : EReal) + (c : EReal))
    {τ : ℝ} (hτ : 0 < τ) (hε : 0 < ε) (T : ℝ) :
    ∃ R : ℝ, T < R ∧ ∃ (D S : Set (Model.X n)) (d : ℝ),
      Replacement g E (E ∩ closedBall 0 R) (E \ closedBall 0 R) D ε ∧
      Model.body S ∧ volume S = volume K ∧
      {x | signedSupport K x ≤ -τ} ⊆ S ∧ S ⊆ {x | signedSupport K x ≤ τ} ∧
      DefectRealized S ((E ∩ closedBall 0 R) ∪ D) d ∧ d < c + 3*ε := by
  have hvE : volume E ≠ ⊤ := he.2.2.trans_ne ENNReal.ofReal_ne_top
  have hi := (energy_lt_top_iff_integrableOn he.2.1 hvE hg).mp hfin
  obtain ⟨f,hf,hiF,hbound⟩ := exists_bregman_majorant hg hm.1.1 hvE hi
  obtain ⟨B,hB⟩ := eventually_atTop.1
    ((outside_cost_tendsto he.2.1.1 hvE hiF 0).eventually
      (gt_mem_nhds (ENNReal.ofReal_pos.mpr hε)))
  obtain ⟨R,hR,D,h⟩ := exists_bounded_replacement hn hg he.2.1 hvE hε (max T B)
  let F := (E ∩ closedBall (0 : Model.X n) R) ∪ D
  have hF : Model.adm v F := h.adm he
  have hK := (convex_min_properties (by omega : 1 ≤ n) hv hg hm).1
  have hcost : Model.bregman g K E ≤ Model.bregman g K F + ENNReal.ofReal ε :=
    (h.bregman_le hm.1.1.measurableSet hf hbound).trans
      (add_le_add le_rfl (hB R (le_trans (le_max_right T B) hR.le)).le)
  have hb := EReal.coe_ennreal_le_coe_ennreal_iff.mpr hcost
  rw [EReal.coe_ennreal_add,EReal.coe_ennreal_ofReal,max_eq_left hε.le] at hb
  have hu : Model.energy g F ≤
      Model.energy g K + (Model.bregman g K F : EReal) + ((c + ε + ε : ℝ) : EReal) := by
    refine (h.energy_le hg he.2.1 hvE hi).trans ((add_le_add hbudget le_rfl).trans ?_)
    rw [EReal.coe_add, EReal.coe_add, add_comm (c : EReal) (ε : EReal), ← add_assoc, ← add_assoc,
      add_assoc (Model.energy g K) (Model.bregman g K F : EReal)]
    exact add_le_add (add_le_add (add_le_add le_rfl hb) le_rfl) le_rfl
  obtain ⟨S,d,hS,hvol,hlo,hhi,hd,hsmall⟩ := exists_small_defect (by omega : 1 ≤ n) hv hg hm
    h.bound hF.2.1 (hF.2.2.trans hm.2.1.symm) hτ (show c+ε+ε < c+3*ε by linarith)
    (fun _ hπ => all_plans_upper hm.1.1 hK.2.1 h.bound hF.2.1 hg hu hπ)
  exact ⟨R,(max_lt_iff.mp hR).1,D,S,d,h,hS,hvol,hlo,hhi,hd,hsmall⟩


end Crossing.Contact
end
