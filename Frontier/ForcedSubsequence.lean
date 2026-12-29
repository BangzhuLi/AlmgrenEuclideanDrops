module

public import Frontier.ForcedBoundary
public import Frontier.CalibratedSubsequence

@[expose] public section

/-! Both estimates use the very same graphs and translations. -/
open Set Filter MeasureTheory LiMath.Analysis
open scoped Topology ENNReal
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K : Set (Model.X n)} {g : Model.X n → ℝ} {v c : ℝ}
  {E S : ℕ → Set (Model.X n)} {d η ε : ℕ → ℝ}

def BoundaryEscape (h : CalibratedFailure g v K E S d η ε) : Prop :=
  ∃ (L : ℝ) (k : ℕ → ℕ) (u : ℕ → Model.X n), 0 < L ∧ StrictMono k ∧
    (∀ i w, (∫ x in S (k i), min 1 (‖h.forward (k i) x-x-u i‖ ^ 2)) ≤
      ∫ x in S (k i), min 1 (‖h.forward (k i) x-x-w‖ ^ 2)) ∧
    (∀ i, (∫ x in S (k i), min 1 (‖h.forward (k i) x-x-u i‖ ^ 2)) ≤ L * d (k i)) ∧
    Tendsto (fun i => (∫ x in S (k i), min 1 (‖h.forward (k i) x-x-u i‖ ^ 2)) /
      (Model.asymmetry K (E (k i)))^2) atTop (𝓝 0) ∧
    ∀ A : ℝ, ∀ᶠ i in atTop, ∃ V : Model.X n → Model.X n, ContDiff ℝ 1 V ∧
      (∀ y, ‖V y‖ ≤ (outerHeight (S (k i)) (u i) y)^2) ∧
      A * η (k i) < ∫ y in E (k i), traceDiv V y

theorem CalibratedFailure.boundary_escape (h : CalibratedFailure g v K E S d η ε)
    (hn : 1 ≤ n) (hv : 0 < v) (hg : Model.potential g) (hm : Model.convexMin g v K)
    (hc : 0 < c)
    (hch : ∀ j p w, Outer (S j) p w → ∀ y ∈ S j, c * ‖y-p‖^2 ≤ inner ℝ w (p-y)) :
    BoundaryEscape h := by
  obtain ⟨L,k,u,hL,hk,hmin,hu,ht⟩ := h.trunc_subsequence hn hv hg hm hc hch
  exact ⟨L,k,u,hL,hk,hmin,hu,ht,h.failure.large_boundary hn hv hm
    h.forward_measurable h.forward_push hL hk hu⟩

end Crossing.Contact
end
