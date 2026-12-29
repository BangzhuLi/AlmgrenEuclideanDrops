module

public import Frontier.AlmgrenConvexity

@[expose] public section

/-! Strict comparison away from bodies and compact equality reduction. -/
open Set Filter MeasureTheory Metric LiMath.Analysis
open MeasureTheory.Measure
open scoped Topology ContDiff NNReal ENNReal Pointwise
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K : Set (Model.X n)} {p u x : Model.X n} {r t b : ℝ}
variable {g : Model.X n → ℝ} {v a : ℝ}

variable {E A D : Set (Model.X n)} {y : Model.X n} {ε d B τ : ℝ}
open Crossing.Jacobian Crossing.Alex

/-- Interior perimeter cannot persist at equality, even for unbounded competitors. -/
theorem strict_comparison_of_local_perimeter
    (hn : 2 ≤ n) (hv : 0 < v) (hg : Model.potential g)
    (hm : Model.convexMin g v K) (he : Model.adm v E) (hfin : Model.energy g E < ⊤)
    (hy : y ∈ interior (convexHull ℝ (volume.restrict E).support))
    (hp : ∀ r : ℝ, 0 < r → 0 < Model.perimeterIn E (ball y r)) :
    Model.energy g K + (Model.bregman g K E : EReal) < Model.energy g E := by
  refine lt_of_le_of_ne (convex_min_bregman hn hv hg hm he) ?_
  intro heq
  obtain ⟨r,hr,h⟩ := equality_perimeterIn_zero hn hv hg hm he hfin heq hy
  exact (hp r hr).ne' h

theorem strict_comparison_of_no_body
    (hn : 2 ≤ n) (hv : 0 < v) (hg : Model.potential g)
    (hm : Model.convexMin g v K) (he : Model.adm v E) (hfin : Model.energy g E < ⊤)
    (h : ¬ ∃ S, Model.body S ∧ E =ᵐ[volume] S) :
    Model.energy g K + (Model.bregman g K E : EReal) < Model.energy g E := by
  refine lt_of_le_of_ne (convex_min_bregman hn hv hg hm he) ?_
  exact fun heq => h ⟨_,equality_convex_body hn hv hg hm he hfin heq⟩

/-- Move an equality problem to a fixed compact target. All assertions below
hold for the representative, including the exact Bregman equality. -/
theorem equality_body_reduction (hn : 2 ≤ n) (hv : 0 < v) (hg : Model.potential g)
    (hm : Model.convexMin g v K) (he : Model.adm v E) (hfin : Model.energy g E < ⊤)
    (heq : Model.energy g K + (Model.bregman g K E : EReal) = Model.energy g E) :
    ∃ F, Model.body F ∧ E =ᵐ[volume] F ∧ Model.adm v F ∧ Model.energy g F < ⊤ ∧
      Model.energy g K + (Model.bregman g K F : EReal) = Model.energy g F := by
  obtain ⟨hb,ha⟩ := equality_convex_body hn hv hg hm he hfin heq
  refine ⟨_,hb,ha,⟨hv,⟨hb.1.measurableSet,?_⟩,(measure_congr ha).symm.trans he.2.2⟩,?_,?_⟩
  · rw [← perimeter_congr_ae ha]
    exact he.2.1.2
  · rwa [← energy_congr_ae g ha]
  · rwa [← energy_congr_ae g ha,← bregman_target_congr_ae g K ha]

end Crossing.Contact
end
