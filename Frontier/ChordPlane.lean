module

public import Frontier.ChordData
public import Frontier.ChordPositive

@[expose] public section

/-! The two-dimensional approximation has uniform quadratic support for
general convex potentials, including nonsmooth potentials. -/
open Set Filter Metric MeasureTheory LiMath.Analysis
open scoped Topology ContDiff NNReal ENNReal Pointwise
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K S : Set (Model.X n)} {x y z p u v : Model.X n}
  {g k φ H : Model.X n → ℝ} {r R c b a s h t M ε : ℝ}


theorem convex_min_plane_chord_approximation {g : Model.X 2 → ℝ}
    {S : Set (Model.X 2)} {v : ℝ} (hv : 0 < v) (hg : Model.potential g)
    (hm : Model.convexMin g v S) :
    ∃ C M : ℝ, 0 < C ∧ ChordApproximation g S C M := by
  obtain ⟨c,hc,hq⟩ := convex_min_plane_quadratic hv hg hm
  exact convex_min_chord_approximation (by decide) hv hg hm hc hq

end Crossing.Contact
end
