module

public import Frontier.Model
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.MeasureTheory.Integral.Bochner.Set

@[expose] public section

/-! Local weak control of displacements and translated averages on a fixed target. -/
open Set Filter Metric MeasureTheory
open scoped Topology
noncomputable section
namespace Crossing.Contact

def LocalWeakDisplacement {n : ℕ} (F : Set (Model.X n))
    (D : ℕ → Model.X n → Model.X n) : Prop :=
  ∀ a ∈ interior F, ∃ R : ℝ, 0 < R ∧
    ∀ C : ℝ, 0 < C → ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      ∀ j (φ : Model.X n → ℝ), ContDiff ℝ 1 φ → tsupport φ ⊆ ball a R →
        (∀ z, |φ z| ≤ C) → ∀ v w : Model.X n, ‖v‖ ≤ 1 → ‖w‖ ≤ 1 →
          |∫ z in F, fderiv ℝ φ z v * inner ℝ (D j z) w| ≤ ε j

def displacementAverage {n : ℕ} (F : Set (Model.X n)) (D : Model.X n → Model.X n)
    (κ : Model.X n → ℝ) (x : Model.X n) : Model.X n :=
  ∫ z in F, κ (z - x) • D z

end Crossing.Contact
end
