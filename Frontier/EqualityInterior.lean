module

public import Frontier.EqualitySequence

@[expose] public section

/-! Vanishing interior perimeter from equality, including unbounded targets. -/
open Set Filter MeasureTheory Metric LiMath.Analysis
open MeasureTheory.Measure
open scoped Topology ContDiff NNReal ENNReal Pointwise
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K : Set (Model.X n)} {p u x : Model.X n} {r t b : ℝ}
variable {g : Model.X n → ℝ} {v a : ℝ}

variable {E A D : Set (Model.X n)} {y : Model.X n} {ε d B τ : ℝ}
open Crossing.Jacobian Crossing.Alex

/-- In the interior of the hull, equality forces the local distributional
divergence test to vanish in the variational sense. No finite diameter is required. -/
theorem equality_zero_test (hn : 2 ≤ n) (hv : 0 < v) (hg : Model.potential g)
    (hm : Model.convexMin g v K) (he : Model.adm v E) (hfin : Model.energy g E < ⊤)
    (heq : Model.energy g K + (Model.bregman g K E : EReal) = Model.energy g E)
    (hy : y ∈ interior (convexHull ℝ (volume.restrict E).support)) :
    ∃ r : ℝ, 0 < r ∧ ∀ Z, Model.test Z (ball y r) → (∫ z in E, traceDiv Z z) ≤ 0 := by
  obtain ⟨s,r,T,c,hs,hr,hc,hcF⟩ := uniform_local_loss hn he.2.1.1 hm.1 hy
  obtain ⟨η,R,P,S,f,hη,hR,hp,hd,_,_⟩ := equality_defect_sequence hn hv hg hm he hfin heq hs T
  refine ⟨r,hr,?_⟩
  intro Z hz
  have hi : Integrable (traceDiv Z) := by
    have h := integrable_divField_test hz
    simpa only [show Model.divField Z = traceDiv Z from funext (divField_eq_traceDiv Z)] using h
  have hlim := (replacement_integral_tendsto he.2.1.1 (he.2.2.trans_ne ENNReal.ofReal_ne_top)
    hR hp hi).const_mul c
  have ht := hη.const_mul 3
  rw [mul_zero] at ht
  apply nonpos_of_mul_nonpos_right _ hc
  refine le_of_tendsto_of_tendsto hlim ht (Eventually.of_forall fun j => ?_)
  obtain ⟨_,hsj,hTj,hSj,_,hlo,hhi,hF,hf⟩ := hd j
  refine (hcF (S j) _ (f j) hSj (fun z h => hlo (le_trans h (neg_le_neg hsj.le)))
    (fun z h => le_trans (hhi h) hsj.le) ?_ (hp j).bound (hp j).finite hF Z hz).trans hf.le
  exact fun z h => Or.inl ⟨h.1,closedBall_subset_closedBall hTj.le h.2⟩

theorem equality_perimeterIn_zero (hn : 2 ≤ n) (hv : 0 < v) (hg : Model.potential g)
    (hm : Model.convexMin g v K) (he : Model.adm v E) (hfin : Model.energy g E < ⊤)
    (heq : Model.energy g K + (Model.bregman g K E : EReal) = Model.energy g E)
    (hy : y ∈ interior (convexHull ℝ (volume.restrict E).support)) :
    ∃ r : ℝ, 0 < r ∧ Model.perimeterIn E (ball y r) = 0 := by
  obtain ⟨r,hr,h⟩ := equality_zero_test hn hv hg hm he hfin heq hy
  refine ⟨r,hr,nonpos_iff_eq_zero.mp ?_⟩
  unfold Model.perimeterIn
  refine iSup_le fun Z => iSup_le fun hz => ?_
  simp only [divField_eq_traceDiv]
  exact (ENNReal.ofReal_eq_zero.mpr (h Z hz)).le


end Crossing.Contact
end
