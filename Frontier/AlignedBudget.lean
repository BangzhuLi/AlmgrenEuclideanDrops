module

public import Frontier.InteriorCenter
public import Frontier.CollarInverse

@[expose] public section

/-! Integrate the local gradient control of a smoothed inverse
and pass to aligned data without postulating an oscillation estimate. -/
open Set Filter Metric MeasureTheory
open scoped ENNReal Topology NNReal
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian
variable {n : ℕ} {K E V S : Set (Model.X n)}
  {p T : Model.X n → Model.X n} {d : Model.X n → ℝ}
  {δ b B C D A G H₀ r : ℝ}
  {φ Φ ψ : Model.X n → ℝ}
  {H U : Model.X n → Model.X n →L[ℝ] Model.X n}
  {L R : ℝ≥0}

/-- The density and singular budgets are separate. Only approximation
of the zero extension inside V is needed. -/
def InteriorGradientApprox (V : Set (Model.X n)) (Z : Model.X n → Model.X n)
    (A D G H₀ δ : ℝ) : Prop :=
  ∃ (W : ℕ → Model.X n → Model.X n) (e s : ℕ → Model.X n → ℝ) (ε : ℕ → ℝ),
    (∀ j, ContDiff ℝ 1 (W j)) ∧
    (∀ j x, x ∈ V → ‖W j x‖ ≤ A) ∧
    (∀ j, IntegrableOn (e j) V volume) ∧ (∀ j, IntegrableOn (s j) V volume) ∧
    (∀ j, ∀ᵐ x ∂volume.restrict V, 0 ≤ e j x) ∧
    (∀ j, ∀ᵐ x ∂volume.restrict V, 0 ≤ s j x) ∧
    (∀ j, ∀ᵐ x ∂volume.restrict V, ‖fderiv ℝ (W j) x‖ ≤
      D * (Real.sqrt (e j x) + e j x) + s j x) ∧
    (∀ j, (∫ x in V, e j x) ≤ G * δ + ε j) ∧
    (∀ j, (∫ x in V, s j x) ≤ H₀ * δ + ε j) ∧
    Tendsto ε atTop (𝓝 0) ∧
    ∀ᵐ x ∂volume.restrict V, Tendsto (fun j => W j x) atTop (𝓝 (Z x))

theorem aligned_collar_data_of_gradient
    (hk : Model.body K) (hE : MeasurableSet E)
    (ht : TransportConclusion volume K E p φ Φ ψ H U L R)
    (hT : Measurable T) (hinv : LeftInvOn T p K)
    (hv : IsOpen V) (hcv : Convex ℝ V) (hnv : V.Nonempty)
    (hR : 0 ≤ r) (hr : ∀ x ∈ V, ‖x‖ ≤ r) (hA : 0 ≤ A) (hD : 0 ≤ D)
    (hd : AEStronglyMeasurable d (volume.restrict K))
    (hbd : ∀ᵐ x ∂volume.restrict K, |d x| ≤ B)
    (hpos : ∀ᵐ x ∂volume.restrict K, x ∉ S → b ≤ d x)
    (hw : WeightedDisplacementTest K (gradient Φ ∘ p) d δ C) (t : Model.X n)
    (hc : ∀ᵐ x ∂volume.restrict K, x ∈ S → gradient Φ (p x) + -t ∈ V)
    (ha : InteriorGradientApprox V
      (((fun z => z + -t) '' E).indicator (fun y => y - T (gradient ψ (y+t)))) A D G H₀ δ) :
    HasAlignedCollarData K (gradient Φ ∘ p) δ b B C
      (4 * mixedPoincareConstant n r A * ((D^2+D)*G + H₀)) := by
  have hm : MeasurableSet ((fun z => z + -t) '' E) :=
    (MeasurableEquiv.addRight (-t)).measurableEmbedding.measurableSet_image' hE
  have hb : Bornology.IsBounded V :=
    (isBounded_closedBall (x := (0 : Model.X n)) (r := r)).subset
      (fun x hx => mem_closedBall_zero_iff.mpr (hr x hx))
  obtain ⟨W,e,s,ε,hc1,hB,hei,hsi,hen,hsn,hle,he,hs,hε,hlim⟩ := ha
  obtain ⟨a,_,_,hcost⟩ := exists_collar_center_of_density_approx
    (X := fun y => T (gradient ψ (y+t))) hm hv.measurableSet hb hcv
    (hv.measure_pos volume hnv).ne' hR hA hr hc1 hB hD hei hsi hen hsn hle he hs hε hlim
  exact aligned_collar_data hk hE ht hT hinv hv.measurableSet hb hd hbd hpos hw t a hc hcost

end Crossing.Contact
end
