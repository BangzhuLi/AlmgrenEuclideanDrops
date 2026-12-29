module

public import Frontier.ChordApprox

@[expose] public section

/-! Uniform geometric witnesses retained across all tolerances. -/
open Set Filter Metric MeasureTheory LiMath.Analysis
open scoped Topology ContDiff NNReal ENNReal Pointwise
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K S : Set (Model.X n)} {x y z p u v : Model.X n}
  {g k φ H : Model.X n → ℝ} {r R c b a s h t M ε : ℝ}


def ChordGeometry (K : Set (Model.X n)) (c M : ℝ) : Prop :=
  QuadraticSupport K c ∧
    ∃ f : Model.X n → ℝ, StationaryGeometry f K 0 ∧ ConvexOn ℝ K f ∧
      ∀ x ∈ K, 0 - f x ≤ M

def ChordApproximation (g : Model.X n → ℝ) (K : Set (Model.X n)) (c M : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ (S : Set (Model.X n)) (H : Model.X n → ℝ),
      Model.body S ∧ volume S = volume K ∧
      {x | signedSupport K x ≤ -ε} ⊆ S ∧ S ⊆ {x | signedSupport K x ≤ ε} ∧
      ContDiff ℝ 2 H ∧ (∀ b : ℝ, Model.stationary (fun x => b - H x) S b) ∧
      (∀ x ∈ frontier S, |H x + g x - surfacePressure K g| ≤ ε) ∧ ChordGeometry S c M

theorem convex_min_chord_approximation {v : ℝ} (hn : 1 ≤ n) (hv : 0 < v)
    (hg : Model.potential g) (hm : Model.convexMin g v K)
    (hc : 0 < c) (hq : QuadraticSupport K c) :
    ∃ C M : ℝ, 0 < C ∧ ChordApproximation g K C M :=
  convex_min_approx_quadratic hn hv hg hm hc hq

end Crossing.Contact
end
