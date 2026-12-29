module

public import Frontier.BudgetDefect
public import Frontier.InteriorLoss
public import Frontier.ReplacementLimit

@[expose] public section

/-! Exhaustion under a real bound on the Bregman comparison remainder. -/
open Set Filter MeasureTheory Metric LiMath.Analysis
open MeasureTheory.Measure
open scoped Topology ContDiff NNReal ENNReal Pointwise
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K : Set (Model.X n)} {p u x : Model.X n} {r t b : ℝ}
variable {g : Model.X n → ℝ} {v a : ℝ}

variable {E A D : Set (Model.X n)} {y : Model.X n} {ε d B τ : ℝ}
open Crossing.Jacobian Crossing.Alex

/-- Keep the genuine transport pair on every step of the approximation,
with an arbitrarily prescribed minimum radius for the retained core. -/
theorem budget_defect_sequence (hn : 2 ≤ n) (hv : 0 < v) (hg : Model.potential g)
    (hm : Model.convexMin g v K) (he : Model.adm v E) (hfin : Model.energy g E < ⊤)
    {c : ℝ} (hbudget : Model.energy g E ≤ Model.energy g K + (Model.bregman g K E : EReal) + (c : EReal))
    (hτ : 0 < τ) (T : ℝ) :
    ∃ (η R : ℕ → ℝ) (P S : ℕ → Set (Model.X n)) (f : ℕ → ℝ),
      Tendsto η atTop (𝓝 0) ∧ Tendsto R atTop atTop ∧
      (∀ j, Replacement g E (E ∩ closedBall 0 (R j)) (E \ closedBall 0 (R j)) (P j) (η j)) ∧
      (∀ j, 0 < η j ∧ η j < τ ∧ T < R j ∧ Model.body (S j) ∧ volume (S j) = volume K ∧
        {z | signedSupport K z ≤ -η j} ⊆ S j ∧ S j ⊆ {z | signedSupport K z ≤ η j} ∧
        DefectRealized (S j) ((E ∩ closedBall 0 (R j)) ∪ P j) (f j) ∧ f j < c + 3*η j) ∧
      (∀ᵐ x ∂volume, ∀ᶠ j in atTop, x ∈ S j ↔ x ∈ K) ∧
      Tendsto (fun j => volume (symmDiff ((E ∩ closedBall 0 (R j)) ∪ P j) E)) atTop (𝓝 0) := by
  obtain ⟨η,_,_,_,hη,_,_,hη0,_⟩ := exists_seq_strictAnti_strictMono_tendsto hτ
  choose R hR P S f hp hb hv' hlo hhi hd hf using fun j =>
    budget_small_defect hn hv hg hm he hfin hbudget (hη j).1 (hη j).1 (max T (j:ℝ))
  have hRt : Tendsto R atTop atTop := tendsto_atTop_mono
    (fun j => (max_lt_iff.mp (hR j)).2.le) tendsto_natCast_atTop_atTop
  refine ⟨η,R,P,S,f,hη0,hRt,hp,fun j => ⟨(hη j).1,(hη j).2,(max_lt_iff.mp (hR j)).1,
    hb j,hv' j,hlo j,hhi j,hd j,hf j⟩,
    signed_sandwich_ae (by omega : 1 ≤ n) hm.1 hη0 hlo hhi,?_⟩
  have ht := (outside_volume_tendsto he.2.1.1 (he.2.2.trans_ne ENNReal.ofReal_ne_top) 0).comp hRt
  have hh := ht.add ht
  rw [zero_add] at hh
  exact hh.congr' (Eventually.of_forall fun j => (replacement_symmDiff (hp j)).symm)


end Crossing.Contact
end
