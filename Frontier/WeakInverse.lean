module

public import Frontier.WeakTest
public import Frontier.InverseTarget
public import Frontier.DirectionalCost
public import Frontier.UniformSlope
public import Frontier.FixedStrong
public import Frontier.LocalGradient

@[expose] public section

/-! One inverse and both cost densities, chosen independently of every
localization and every scalar test. -/
open Set Filter MeasureTheory MeasureTheory.Measure Metric
open scoped Topology NNReal ENNReal
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian Crossing.Alex

variable {n : ℕ} {K E : Set (Model.X n)} {p T : Model.X n → Model.X n}
    {φ Φ ψ β J f : Model.X n → ℝ} {H U : Model.X n → Model.X n →L[ℝ] Model.X n}
    {B C R : ℝ≥0} {Y : ℕ → Model.X n → Model.X n} {v w : Model.X n} {M L : ℝ}

variable {r d : ℝ}

def heightScale (r : ℝ) : ℝ≥0 := Real.toNNReal (Real.sqrt (1 + r^2))
def slopeFactor (r L : ℝ) : ℝ := Real.sqrt (1 + r^2) * Real.sqrt (1 + L^2)
def extensionScale (n : ℕ) (r : ℝ) : ℝ≥0 :=
  lipschitzExtensionConstant (Model.X n) * heightScale r

structure WeakInverse (K E : Set (Model.X n)) (r d : ℝ)
    (D : Model.X n → Model.X n) (j h ψ : Model.X n → ℝ) : Prop where
  meas : Measurable D
  inside : ∀ᵐ y ∂volume.restrict E, y + D y ∈ K
  cost : IntegrableOn j E
  trace : IntegrableOn h E
  pos : ∀ᵐ y ∂volume.restrict E, 0 ≤ j y
  hpos : ∀ᵐ y ∂volume.restrict E, 0 ≤ h y
  small : (∫ y in E, j y) ≤ d
  bound : (∫ y in E, h y) ≤ (Model.perimeter E).toReal
  slopes : ∃ (L C : ℝ≥0) (u : Model.X n → Model.X n) (δ : ℝ),
    Supports (envelope K) u K ∧ LipschitzOnWith L u K ∧ 0 < δ ∧
    ConvexOn ℝ univ ψ ∧ LipschitzWith C ψ ∧
    (volume.restrict E).map (gradient ψ) =
      (volume.restrict K).map (slope (envelope K) u δ)
  test : ∀ (a : Model.X n) (s L : ℝ), 0 < s →
    (∀ z ∈ ball a s, ‖gradient ψ z‖ ≤ L) →
    ∀ (f : Model.X n → ℝ), ContDiff ℝ 1 f → tsupport f ⊆ ball a (s / 2) →
      tsupport f ⊆ interior E → ∀ M : ℝ, 0 ≤ M → (∀ z, |f z| ≤ M) →
      ∀ v w : Model.X n, ‖v‖ ≤ 1 → ‖w‖ ≤ 1 →
      ∃ F : Model.X n → ℝ,
        (∀ᵐ y ∂volume.restrict E, |F y| ≤ M * rootControl (heightScale r)
          (slopeFactor r L * j y) (W L ^ 3 * h y)) ∧
        |(∫ y in E, fderiv ℝ f y v * inner ℝ (D y) w) + (∫ y in E, F y)| ≤
          M * (extensionScale n r : ℝ) * W L ^ 3 * d

end Crossing.Contact
end
