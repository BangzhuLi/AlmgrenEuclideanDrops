module

public import Frontier.BregmanCut
public import Frontier.BoundedExistence
public import Frontier.StrictBregman

@[expose] public section

/-! From bounded comparison to all competitors of finite perimeter. -/
open Set Filter MeasureTheory Metric
open MeasureTheory.Measure
open scoped Topology ContDiff NNReal ENNReal Pointwise
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K : Set (Model.X n)} {p u x : Model.X n} {r t b : ℝ}
variable {g : Model.X n → ℝ} {v a : ℝ}

variable {E A C D : Set (Model.X n)} {q : Model.X n} {ε R ρ : ℝ}

/-- Neither boundedness nor a moment condition is required of the target. -/
theorem convex_min_bregman (hn : 2 ≤ n) (hv : 0 < v) (hg : Model.potential g)
    (hm : Model.convexMin g v K) (he : Model.adm v E) :
    Model.energy g K + (Model.bregman g K E : EReal) ≤ Model.energy g E := by
  by_cases h : Model.energy g E = ⊤
  · rw [h]
    exact le_top
  have hvE : volume E ≠ ⊤ := he.2.2.trans_ne ENNReal.ofReal_ne_top
  have hi := (energy_lt_top_iff_integrableOn he.2.1 hvE hg).mp (lt_top_iff_ne_top.mpr h)
  have hr := energy_eq_real he.2.1 hvE (potential_bddBelow hg) hi
  rw [hr]
  apply ereal_le_of_arbitrarily_small_error
  intro ε hε
  obtain ⟨F,hb,hf,hfE,hc⟩ := exists_bounded_competitor hn hg hm.1.1 he hi hε
  obtain ⟨_,_,_,_,hF,_⟩ := convex_min_bounded_plan (by omega : 1 ≤ n) hv hg hm hb hf
  have hB := EReal.coe_ennreal_le_coe_ennreal_iff.mpr hc
  rw [EReal.coe_ennreal_add,EReal.coe_ennreal_ofReal,max_eq_left hε.le] at hB
  rw [hr] at hfE
  refine (add_le_add (le_refl (Model.energy g K)) hB).trans ?_
  rw [← add_assoc]
  exact add_le_add (hF.trans hfE) le_rfl

theorem convex_min_global (hn : 2 ≤ n) (hv : 0 < v) (hg : Model.potential g)
    (hm : Model.convexMin g v K) : Model.minimizer g v K := by
  obtain ⟨hk,_,ht,heq⟩ := convex_min_properties (by omega : 1 ≤ n) hv hg hm
  refine ⟨hk,ht,?_,fun _ he => (le_add_of_nonneg_right
    (EReal.coe_ennreal_nonneg _)).trans (convex_min_bregman hn hv hg hm he)⟩
  rw [heq]
  exact EReal.bot_lt_coe _

theorem minimizer_profile (hm : Model.minimizer g v K) :
    Model.profile g v = Model.energy g K := by
  unfold Model.profile
  exact le_antisymm (iInf₂_le K hm.1) (le_iInf₂ hm.2.2.2)

theorem minimizer_bregman_zero (hn : 2 ≤ n) (hv : 0 < v) (hg : Model.potential g)
    (hm : Model.convexMin g v K) (he : Model.minimizer g v E) :
    Model.bregman g K E = 0 := by
  obtain ⟨hk,_,_,hr⟩ := convex_min_properties (by omega : 1 ≤ n) hv hg hm
  have h := (convex_min_bregman hn hv hg hm he.1).trans (he.2.2.2 K hk)
  rw [hr] at h
  by_contra hz
  have hp := EReal.coe_ennreal_lt_coe_ennreal_iff.mpr (pos_iff_ne_zero.mpr hz)
  rw [EReal.coe_ennreal_zero] at hp
  exact (not_lt_of_ge h) (by simpa only [add_zero] using
    (EReal.add_lt_add_left_coe hp ((Model.perimeter K).toReal + ∫ x in K, g x)))

theorem strict_global_unique (hn : 2 ≤ n) (hv : 0 < v) (hg : Model.potential g)
    (hm : Model.convexMin g v K) (hs : StrictConvexOn ℝ univ g)
    (he : Model.minimizer g v E) : E =ᵐ[volume] K :=
  strict_sets_eq_of_bregman_zero hs hm.1.1 he.1.2.1.1 (he.1.2.2.trans hm.2.1.symm)
    (minimizer_bregman_zero hn hv hg hm he)


end Crossing.Contact
end
