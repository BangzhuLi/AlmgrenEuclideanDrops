module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz

@[expose] public section

/-! Radial kernels used for the mean estimate of second differences. -/
namespace Crossing.Contact

structure RankKernel (d : ℕ) (R ε : ℝ) (φ q : ℝ → ℝ) : Prop where
  lipφ : LocallyLipschitz φ
  lipq : LocallyLipschitz q
  zero : ∀ t, R ≤ t → φ t = 0 ∧ q t = 0
  nonneg : ∀ t, 0 ≤ t → 0 ≤ φ t ∧ 0 ≤ q t
  diff : ∀ t, 0 < t → t < R → HasDerivAt φ (-(t*q t)) t
  small : ∀ t, 0 < t → t < ε → φ t ≤ 1/ε^d ∧ q t ≤ 1/ε^d ∧ ∃ l, HasDerivAt q l t ∧ l ≤ 0
  large : ∀ t, ε < t → t < R → φ t ≤ t*q t ∧ ∃ l, HasDerivAt q l t ∧
    1 ≤ -t*l-(d:ℝ)*q t ∧ t*q t ≤ R*(-t*l-(d:ℝ)*q t)

end Crossing.Contact
