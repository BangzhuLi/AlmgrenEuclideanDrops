module

public import Frontier.OuterBound
public import Frontier.OuterFailure
public import Frontier.SignedLayer
public import Frontier.LevelDomain

@[expose] public section

/-! What a putative counterexample must force on the *same* translated
target. The witnesses are ordinary C¹ test fields controlled by the
outer distance squared. Their flux has arbitrarily large loss ratio. -/
open Set Filter Metric MeasureTheory LiMath.Analysis
open scoped Topology ENNReal
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K : Set (Model.X n)} {g : Model.X n → ℝ} {v : ℝ}
  {E S : ℕ → Set (Model.X n)} {d η ε : ℕ → ℝ}

theorem SquareFailure.forced_flux (h : SquareFailure g v K E S d η ε)
    (hn : 1 ≤ n) (hv : 0 < v) (hm : Model.convexMin g v K)
    (B C : ℝ) :
    ∀ᶠ j in atTop, ∀ u : Model.X n,
      (∫ y in E j, (outerHeight (S j) u y)^2) ≤ B * η j →
      ∃ V : Model.X n → Model.X n, ContDiff ℝ 1 V ∧
        (∀ y, ‖V y‖ ≤ (outerHeight (S j) u y)^2) ∧
        C * η j < ∫ y in E j, traceDiv V y := by
  obtain ⟨p,s,hs,hi⟩ := signed_inner_ball hn hm.1
  let r := min s 1
  have hr : 0 < r := lt_min hs one_pos
  have hi' : closedBall p r ⊆ {x | signedSupport K x ≤ -s} :=
    (closedBall_subset_closedBall (min_le_left _ _)).trans hi
  have hb : closedBall p r ⊆ K := by
    intro x hx
    exact (signedSupport_nonpos_iff hn hm.1).mp
      (le_trans (hi' hx) (neg_nonpos.mpr hs.le))
  obtain ⟨D,hD⟩ := (signed_sublevel_compact hn hm.1 2).isBounded.subset_closedBall p
  let R := max 1 D
  have hR : 0 < R := lt_of_lt_of_le one_pos (le_max_left _ _)
  let A := 2 / (r/R)^2
  filter_upwards [h.exterior hn hv hm hr (min_le_right _ _) hb (A*C+B),
    h.limit.eventually (gt_mem_nhds hr)] with j hx ht
  have hp : signedSupport (S j) p ≤ -r := by
    apply signedSupport_inball hn (h.body j) hr
    intro z hz
    exact h.lower j (le_trans (hi' hz) (neg_le_neg (ht.le.trans (min_le_left _ _))))
  have hu (x) (hh : signedSupport (S j) x ≤ 1) : ‖x-p‖ ≤ R := by
    have h₁ : η j ≤ 1 := ht.le.trans (min_le_right _ _)
    have h₂ := signedSupport_of_outer_inclusion hn hm.1 (h.body j) (h.upper j) x
    rw [← dist_eq_norm]
    exact le_trans (mem_closedBall.mp (hD (show signedSupport K x ≤ 2 by
      linarith only [h₁,h₂,hh]))) (le_max_right _ _)
  intro u hsq
  by_contra! hbad
  have hl := exterior_moment_of_flux hn (h.body j) hp hr hR hu (h.bounded j) u hbad
  exact (not_le.mpr (hx u)) (hl.trans ((add_le_add le_rfl hsq).trans_eq
    (by unfold A; ring)))

end Crossing.Contact
end
