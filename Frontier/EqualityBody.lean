module

public import Frontier.EqualityInterior
public import Frontier.HullSupport
public import Frontier.ZeroBall
public import Frontier.ConvexBounded

@[expose] public section

/-! Convex representative of an arbitrary equality target. -/
open Set Filter MeasureTheory Metric LiMath.Analysis
open MeasureTheory.Measure
open scoped Topology ContDiff NNReal ENNReal Pointwise
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K : Set (Model.X n)} {p u x : Model.X n} {r t b : ℝ}
variable {g : Model.X n → ℝ} {v a : ℝ}

variable {E A D : Set (Model.X n)} {y : Model.X n} {ε d B τ : ℝ}
open Crossing.Jacobian Crossing.Alex

theorem body_of_local_zero_test (he : MeasurableSet E) (hp : 0 < volume E)
    (hf : volume E ≠ ⊤) (h : ∀ y ∈ interior (convexHull ℝ (volume.restrict E).support),
      ∃ r : ℝ, 0 < r ∧ ∀ Z, Model.test Z (ball y r) → (∫ z in E, traceDiv Z z) ≤ 0) :
    let S := closure (convexHull ℝ (volume.restrict E).support)
    Model.body S ∧ E =ᵐ[volume] S := by
  intro S
  have ha : E =ᵐ[volume] S := by
    apply ae_eq_closure_hull he hp
    intro y hy
    obtain ⟨r,hr,hz⟩ := h y hy
    exact ⟨r,hr,zero_test_ball_dichotomy he hr hz⟩
  have hc : Convex ℝ S := (convex_convexHull ℝ _).closure
  have hi : (interior S).Nonempty := by
    obtain ⟨x,hx,_⟩ := hull_core_mass he hp
    exact ⟨x,interior_mono subset_closure hx⟩
  have hclosed : IsClosed S := isClosed_closure
  have hb := convex_bounded_of_finite_volume hc hclosed.measurableSet hi
    ((measure_congr ha).symm.trans_ne hf)
  exact ⟨⟨isCompact_iff_isClosed_bounded.mpr ⟨hclosed,hb⟩,hc,hi⟩,ha⟩

/-- Arbitrary finite-energy equality, including competitors not known to minimize. -/
theorem equality_convex_body (hn : 2 ≤ n) (hv : 0 < v) (hg : Model.potential g)
    (hm : Model.convexMin g v K) (he : Model.adm v E) (hfin : Model.energy g E < ⊤)
    (heq : Model.energy g K + (Model.bregman g K E : EReal) = Model.energy g E) :
    let S := closure (convexHull ℝ (volume.restrict E).support)
    Model.body S ∧ E =ᵐ[volume] S := by
  refine body_of_local_zero_test he.2.1.1 ?_ (he.2.2.trans_ne ENNReal.ofReal_ne_top)
    (fun _ => equality_zero_test hn hv hg hm he hfin heq)
  rw [he.2.2]
  exact ENNReal.ofReal_pos.mpr hv


end Crossing.Contact
end
