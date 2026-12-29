module

public import Frontier.GlobalDrops
public import Frontier.EqualityTranslate

@[expose] public section

/-! General-potential conclusions at every positive volume. -/
open Set Filter MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace Crossing.Contact

variable {n : ℕ} {g : Model.X n → ℝ} {v : ℝ} {K E : Set (Model.X n)}

/-- Global minimality gives equality in the Bregman comparison without
any strict convexity or boundedness hypothesis on the minimizer. -/
theorem minimizer_bregman_equality (hn : 2 ≤ n) (hv : 0 < v) (hg : Model.potential g)
    (hk : Model.convexMin g v K) (he : Model.minimizer g v E) :
    Model.energy g K + (Model.bregman g K E : EReal) = Model.energy g E := by
  have hm := convex_min_global hn hv hg hk
  rw [minimizer_bregman_zero hn hv hg hk he,EReal.coe_ennreal_zero,add_zero]
  exact le_antisymm (hm.2.2.2 E he.1) (he.2.2.2 K hm.1)

/-- Necessity uses the inverse transport estimates. Finite energy is
retained exactly where the classification requires it. -/
theorem convex_min_equality_iff_translate
    (hn : 2 ≤ n) (hv : 0 < v) (hg : Model.potential g)
    (hk : Model.convexMin g v K) (he : Model.adm v E) (hfin : Model.energy g E < ⊤) :
    Model.energy g K + (Model.bregman g K E : EReal) = Model.energy g E ↔
      Model.translate K E :=
  ⟨equality_translate hn hv hg hk he hfin, convex_min_translate_equality (by omega : 1 ≤ n) hv hg hk⟩

/-- A translate is a minimizer precisely when it has zero Bregman
cost. Equality in the comparison alone only yields a translate. -/
theorem minimizer_iff_translate_zero
    (hn : 2 ≤ n) (hv : 0 < v) (hg : Model.potential g)
    (hk : Model.convexMin g v K) (he : Model.adm v E) :
    Model.minimizer g v E ↔ Model.translate K E ∧ Model.bregman g K E = 0 := by
  constructor
  · intro hm
    exact ⟨equality_translate hn hv hg hk he hm.2.1 (minimizer_bregman_equality hn hv hg hk hm),
      minimizer_bregman_zero hn hv hg hk hm⟩
  · rintro ⟨ht,hzero⟩
    have heq := convex_min_translate_equality (by omega : 1 ≤ n) hv hg hk ht
    rw [hzero,EReal.coe_ennreal_zero,add_zero] at heq
    refine ⟨he,?_⟩
    rw [← heq]
    exact (convex_min_global hn hv hg hk).2

/-- The fixed-potential, fixed-volume body of Model.generalDrops. -/
theorem general_drops_at (hn : 2 ≤ n) (hv : 0 < v) (hg : Model.potential g) :
    ∃ K : Set (Model.X n), Model.body K ∧ Model.minimizer g v K ∧
      (∀ E, Model.adm v E → Model.energy g K + (Model.bregman g K E : EReal) ≤ Model.energy g E ∧
        (Model.energy g E < ⊤ → (Model.energy g K + (Model.bregman g K E : EReal) =
          Model.energy g E ↔ Model.translate K E))) ∧
      (∀ E, Model.minimizer g v E → Model.translate K E ∧
        (StrictConvexOn ℝ univ g → E =ᵐ[volume] K)) := by
  obtain ⟨K,hk,_⟩ := exists_convex_min (by omega : 1 ≤ n) hv hg
  refine ⟨K,hk.1,convex_min_global hn hv hg hk,?_,?_⟩
  · intro E he
    exact ⟨convex_min_bregman hn hv hg hk he,
      convex_min_equality_iff_translate hn hv hg hk he⟩
  · intro E he
    exact ⟨equality_translate hn hv hg hk he.1 he.2.1 (minimizer_bregman_equality hn hv hg hk he),
      fun hs => strict_global_unique hn hv hg hk hs he⟩

/-- Any pair of global minimizers agree up to one translation modulo null sets. -/
theorem minimizers_translate (hn : 2 ≤ n) (hv : 0 < v) (hg : Model.potential g)
    (hk : Model.minimizer g v K) (he : Model.minimizer g v E) : Model.translate K E := by
  obtain ⟨_,_,_,_,ht⟩ := general_drops_at hn hv hg
  exact translate_trans (translate_symm (ht K hk).1) (ht E he).1

/-- General potential part of Theorem 1, as registered in Model. -/
theorem general_drops (n : ℕ) : Model.generalDrops n := by
  intro hn g v hg hv
  exact general_drops_at hn hv hg

end Crossing.Contact
end
