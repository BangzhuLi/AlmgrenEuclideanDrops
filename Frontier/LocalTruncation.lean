import Frontier.AlignedBudget

/-! Uniform truncation along a shifted sequence from local differential estimates.
The inverse at a physical target y is computed before translating. -/
open Set Filter Metric MeasureTheory
open scoped Topology ENNReal NNReal
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian
variable {n : ℕ} {V S : Set (Model.X n)} {K E : ℕ → Set (Model.X n)}
  {p T : ℕ → Model.X n → Model.X n} {d : ℕ → Model.X n → ℝ}
  {t : ℕ → Model.X n} {δ : ℕ → ℝ}
  {b B C D A G H₀ r : ℝ}
  {φ Φ ψ : ℕ → Model.X n → ℝ}
  {H U : ℕ → Model.X n → Model.X n →L[ℝ] Model.X n}
  {L R : ℕ → ℝ≥0}

theorem collar_data_of_aligned_approximations
    (hk : ∀ j, Model.body (K j)) (he : ∀ j, MeasurableSet (E j))
    (ht : ∀ j, TransportConclusion volume (K j) (E j) (p j) (φ j) (Φ j) (ψ j)
      (H j) (U j) (L j) (R j))
    (hT : ∀ j, Measurable (T j)) (hinv : ∀ j, LeftInvOn (T j) (p j) (K j))
    (hc : IsCompact S) (ho : S ⊆ V)
    (hv : IsOpen V) (hcv : Convex ℝ V) (hnv : V.Nonempty)
    (hR : 0 ≤ r) (hr : ∀ x ∈ V, ‖x‖ ≤ r) (hA : 0 ≤ A) (hD : 0 ≤ D)
    (hlim : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ᵐ x ∂volume.restrict (K j),
      x ∈ S → ‖gradient (Φ j) (p j x) - t j - x‖ < ε)
    (hw : ∀ᶠ j in atTop, AEStronglyMeasurable (d j) (volume.restrict (K j)) ∧
      (∀ᵐ x ∂volume.restrict (K j), |d j x| ≤ B) ∧
      (∀ᵐ x ∂volume.restrict (K j), x ∉ S → b ≤ d j x) ∧
      WeightedDisplacementTest (K j) (gradient (Φ j) ∘ p j) (d j) (δ j) C)
    (ha : ∀ᶠ j in atTop, InteriorGradientApprox V
      (((fun z => z + -t j) '' E j).indicator (fun y => y - T j (gradient (ψ j) (y+t j))))
        A D G H₀ (δ j)) :
    ∀ᶠ j in atTop, HasAlignedCollarData (K j) (gradient (Φ j) ∘ p j) (δ j) b B C
      (4 * mixedPoincareConstant n r A * ((D^2+D)*G + H₀)) := by
  have hland := collar_core_landing (T := fun j x => gradient (Φ j) (p j x)) (t := t)
    hc hv ho hlim
  filter_upwards [hland,hw,ha] with j hj hj' hj''
  exact aligned_collar_data_of_gradient (hk j) (he j) (ht j) (hT j) (hinv j) hv hcv hnv
    hR hr hA hD hj'.1 hj'.2.1 hj'.2.2.1 hj'.2.2.2 (t j) hj hj''

end Crossing.Contact
end
