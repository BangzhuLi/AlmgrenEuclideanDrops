module

public import Frontier.BoundedBregman
public import Frontier.ConvexTranslate

@[expose] public section

/-! The bounded part of the first theorem, including existence. -/
open Set Filter MeasureTheory Metric LiMath.Analysis
open MeasureTheory.Measure
open scoped Topology ContDiff NNReal ENNReal Pointwise
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K : Set (Model.X n)} {p u x : Model.X n} {r t b : ℝ}
variable {g : Model.X n → ℝ} {v a : ℝ}

variable {E : Set (Model.X n)}

/-- Sufficiency of translations. There is no boundedness hypothesis on
the representative E. -/
theorem convex_min_translate_equality (hn : 1 ≤ n) (hv : 0 < v)
    (hg : Model.potential g) (hm : Model.convexMin g v K)
    (ht : Model.translate K E) :
    Model.energy g K + (Model.bregman g K E : EReal) = Model.energy g E :=
  translate_equality_of_bounded_comparison hg hm.1 ht
    (fun _ => convex_min_bounded_comparison hn hv hg hm)

/-- Existence, Bregman bound, one direction of equality, and strict
uniqueness for all essentially bounded competitors of the same volume.
No preselected convex minimizer, smooth approximation or transport
hypothesis appears in the statement. -/
theorem exists_bounded_drops (hn : 1 ≤ n) (hv : 0 < v) (hg : Model.potential g) :
    ∃ K, Model.convexMin g v K ∧ Model.adm v K ∧ Model.energy g K < ⊤ ∧
      ⊥ < Model.energy g K ∧
      (∀ E, Model.adm v E → (∃ T, Bornology.IsBounded T ∧ E =ᵐ[volume] T) →
        Model.energy g K ≤ Model.energy g E ∧
        Model.energy g K + (Model.bregman g K E : EReal) ≤ Model.energy g E ∧
        (StrictConvexOn ℝ univ g → Model.energy g E ≤ Model.energy g K → E =ᵐ[volume] K)) ∧
      ∀ E, Model.translate K E →
        Model.energy g K + (Model.bregman g K E : EReal) = Model.energy g E := by
  obtain ⟨K,hm,ht⟩ := exists_convex_min hn hv hg
  obtain ⟨hk,_,_,he⟩ := convex_min_properties hn hv hg hm
  refine ⟨K,hm,hk,ht,?_,fun _ hf hb => convex_min_ae_bounded hn hv hg hm hb hf,
    fun _ => convex_min_translate_equality hn hv hg hm⟩
  rw [he]
  exact EReal.bot_lt_coe _

end Crossing.Contact
end
