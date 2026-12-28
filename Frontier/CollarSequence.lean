import Frontier.CollarAligned

/-! Sequence form with a fixed limiting core and no regularization
dependence in any of the displacement constants. -/
open Set Filter Metric MeasureTheory LiMath.Analysis
open scoped Topology NNReal ENNReal
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian Crossing.Alex

theorem aligned_collar_of_stationary_sequence
    {n : ℕ} {F Ω : Set (Model.X n)} {K E : ℕ → Set (Model.X n)}
    {u T : ℕ → Model.X n → Model.X n}
    {φ Φ ψ J g : ℕ → Model.X n → ℝ}
    {H U : ℕ → Model.X n → Model.X n →L[ℝ] Model.X n}
    {B R L : ℕ → ℝ≥0} {x t : ℕ → Model.X n}
    {b δ d : ℕ → ℝ} {a c r A C M τ D₀ G₀ H₀ A₀ : ℝ}
    (hF : Model.body F) (hn : 1 ≤ n)
    (h : ∀ j, StationaryGeometry (g j) (K j) (b j))
    (hg : ∀ j, ConvexOn ℝ (K j) (g j)) (hm : ∀ j y, y ∈ K j → b j - g j y ≤ M)
    (hr : ∀ j, K j ⊆ closedBall 0 r)
    (hu : ∀ j, Supports (envelope (K j)) (u j) (K j)) (hl : ∀ j, LipschitzOnWith (B j) (u j) (K j))
    (hc : 0 < c)
    (hch : ∀ j p w, Outer (K j) p w → ∀ y ∈ K j, c * ‖y-p‖^2 ≤ inner ℝ w (p-y))
    (hδ : ∀ j, 0 < δ j) (hδ' : Tendsto δ atTop (𝓝 0))
    (hreg : ∀ᶠ j in atTop, (B j:ℝ) * δ j^2 ≤ A)
    (ha : 0 < a) (hi : ∀ j, closedBall (x j) a ⊆ K j)
    (he : ∀ j, Bornology.IsBounded (E j)) (hf : ∀ j, Model.finitePerimeter (E j))
    (hE : ∀ j, MeasurableSet (E j))
    (hdef : ∀ j, inverseLoss (E j) (ψ j) (U j) + (∫ y in K j, J j y) = d j)
    (hhi : ∀ᶠ j in atTop, K j ⊆ {y | signedSupport F y ≤ τ})
    (hτ : 0 < τ) (hw : τ ≤ collarWidth c a (collarStationaryBound a M A))
    (hT : ∀ j, Measurable (T j))
    (hv : IsOpen Ω) (hcv : Convex ℝ Ω) (hnv : Ω.Nonempty)
    (hR : 0 ≤ C) (hrΩ : ∀ y ∈ Ω, ‖y‖ ≤ C) (hA : 0 ≤ A₀) (hD : 0 ≤ D₀)
    (ho : {y | signedSupport F y ≤ -τ} ⊆ Ω)
    (hgrad : ∀ᶠ j in atTop, InteriorGradientApprox Ω
      (((fun z => z + -t j) '' E j).indicator (fun y => y - T j (gradient (ψ j) (y+t j))))
        A₀ D₀ G₀ H₀ (d j)) :
    let p := fun j => slope (envelope (K j)) (u j) (δ j)
    let C₀ := collarStationaryBound a M A
    (∀ j, TransportConclusion volume (K j) (E j) (p j) (φ j) (Φ j) (ψ j)
      (H j) (U j) (L j) (R j)) →
    (∀ j, TransportDefect (K j) (E j) (p j) (Φ j) (ψ j) (H j) (U j)
      (fun y => (height (envelope (K j)) (δ j) y * W (p j y))⁻¹) (J j)) →
    (∀ j, LeftInvOn (T j) (p j) (K j)) →
    (∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ᵐ y ∂volume.restrict (K j),
      y ∈ {v | signedSupport F v ≤ -τ} → ‖gradient (Φ j) (p j y) - t j - y‖ < ε) →
    ∀ᶠ j in atTop, HasAlignedCollarData (K j) (gradient (Φ j) ∘ p j) (d j)
      (W (1/(2*c)))⁻¹ (4*C₀) (weightedCollarScale n c r a C₀)
      (4 * mixedPoincareConstant n C A₀ * ((D₀^2+D₀)*G₀ + H₀)) := by
  intro p C₀ ht hd hinv hlim
  have hland := collar_core_landing (T := fun j y => gradient (Φ j) (p j y)) (t := t)
    (collar_core_compact hn hF hτ).1 hv ho hlim
  have hd₂ : Tendsto (fun j => δ j ^ 2) atTop (𝓝 0) := by simpa using hδ'.pow 2
  filter_upwards [hreg,hhi,hgrad,hland,hδ'.eventually (ge_mem_nhds zero_lt_one),
    hd₂.eventually (ge_mem_nhds hτ)] with j hj hj' hg' hl' h₁ h₂
  exact aligned_collar_of_stationary hF hn (h j) (hg j) (hm j) (hr j) (hu j) (hl j)
    hc (hch j) (hδ j) h₁ hj (ht j) (hd j) ha (hi j) (he j) (hf j) (hdef j) hj' hw h₂
    (hE j) (hT j) (hinv j) hv hcv hnv hR hrΩ hA hD (t j) hl' hg'

end Crossing.Contact
end
