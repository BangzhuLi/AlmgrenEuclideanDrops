module

public import Frontier.OuterForced

@[expose] public section

/-! Diverging normalized flux is forced along every subsequence on
which the same translated transport has cost bounded by the loss.
No density of the boundary or regularity of the target is imposed. -/
open Set Filter MeasureTheory LiMath.Analysis
open scoped Topology ENNReal
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K : Set (Model.X n)} {g : Model.X n → ℝ} {v c : ℝ}
  {E S : ℕ → Set (Model.X n)} {d η ε : ℕ → ℝ}

theorem SquareFailure.large_boundary (h : SquareFailure g v K E S d η ε)
    (hn : 1 ≤ n) (hv : 0 < v) (hm : Model.convexMin g v K)
    {Y : ℕ → Model.X n → Model.X n}
    (hy : ∀ j, AEMeasurable (Y j) (volume.restrict (S j)))
    (hp : ∀ j, (volume.restrict (S j)).map (Y j) = volume.restrict (E j))
    {L : ℝ} (hL : 0 < L) {k : ℕ → ℕ} (hk : StrictMono k) {u : ℕ → Model.X n}
    (hu : ∀ i, (∫ x in S (k i), min 1 (‖Y (k i) x-x-u i‖ ^ 2)) ≤ L * d (k i))
    (A : ℝ) :
    ∀ᶠ i in atTop, ∃ V : Model.X n → Model.X n, ContDiff ℝ 1 V ∧
      (∀ y, ‖V y‖ ≤ (outerHeight (S (k i)) (u i) y)^2) ∧
      A * η (k i) < ∫ y in E (k i), traceDiv V y := by
  filter_upwards [hk.tendsto_atTop.eventually (h.forced_flux hn hv hm L A)] with i hi
  have hvol : volume (E (k i)) ≠ ⊤ := by
    rw [(h.target (k i)).2.2]
    exact ENNReal.ofReal_ne_top
  apply hi (u i)
  exact (outerHeight_sq_le_trunc hn (h.body (k i)) hvol (hy (k i)) (hp (k i)) (u i)).trans
    ((hu i).trans (mul_le_mul_of_nonneg_left (h.bounds (k i)).2.le hL.le))

end Crossing.Contact
end
