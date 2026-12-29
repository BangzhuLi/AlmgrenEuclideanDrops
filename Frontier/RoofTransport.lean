module

public import Frontier.Coordinates
public import Frontier.Optimality
public import Frontier.Symmetry
public import Frontier.DoubleTransport

@[expose] public section

/-! R22 §5, with no transport, derivative, inverse, or density input.
The geometric antecedent is a Lipschitz family of supporting slopes for
a minorant of the negative half squared norm. -/
open Set MeasureTheory MeasureTheory.Measure
open scoped NNReal ENNReal
noncomputable section
namespace Crossing.Jacobian
open Crossing.OT Crossing.Alex
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [μ.IsAddHaarMeasure]
    {K E : Set X} {δ : ℝ} {F : X → ℝ} {u : X → X} {L R : ℝ≥0}

/-- Regularized change of coordinates and the two-map Jacobian identities
for every bounded measurable competitor of the same volume. -/
theorem regularized_transport
    (hk : IsCompact K) (hc : Convex ℝ K) (hint : (interior K).Nonempty)
    (he : MeasurableSet E) (hR : ∀ y ∈ E, ‖y‖ ≤ R) (hmass : μ K = μ E)
    (hδ : 0 < δ) (hm : ∀ x ∈ K, F x ≤ -(‖x‖^2) / 2)
    (hF : ∀ x ∈ K, ∀ y ∈ K, F x + inner ℝ (u x) (y - x) ≤ F y)
    (hu : LipschitzOnWith L u K) :
    ∃ (C : ℝ≥0) (φ Φ ψ : X → ℝ) (H U : X → X →L[ℝ] X),
      let p := slope F u δ
      let ν := (μ.restrict K).map p
      let σ := μ.restrict E
      ConvexOn ℝ univ φ ∧ LipschitzWith R φ ∧
      (∀ x ∈ interior K, HasGradientAt (fun y => -height F δ y) (p x) x) ∧
      (∀ᵐ x ∂μ.restrict K, ∀ v w, inner ℝ (fderiv ℝ p x v) w =
        inner ℝ v (fderiv ℝ p x w)) ∧
      UniqueQuadratic ν σ (graphPlan ν (gradient Φ)) ∧
      UniqueQuadratic σ ν (graphPlan σ (gradient ψ)) ∧
      TransportConclusion μ K E p φ Φ ψ H U C R := by
  obtain ⟨hsq, hs, hp, c, C, D, hpos, hb, hC, hl⟩ :=
    coordinate_bounds hk hδ hm hF hu
  have hmeas := hl.continuousOn.aemeasurable (μ := μ) hk.measurableSet
  have hne : μ K ≠ 0 := (measure_pos_of_nonempty_interior μ hint).ne'
  obtain ⟨π, Γ, h₁, h₂, hn, hcy, hRΓ, hπ⟩ := OT.cyclicPlan_restrict_map
    hk.measurableSet he hmeas hmass hne hk.measure_lt_top.ne hC hR OT.probability_cyclic
  obtain ⟨φ, Φ, ψ, H, U, hf, hLf, _, h⟩ := double_transport_of_plan
    hk.measurableSet hc hint he hR hF hsq (fun x hx => hδ.trans_le (hs x hx))
    hpos hb hp hl hC h₁ h₂ hn hcy hRΓ hπ
  have hg := gradient_neg_height hF hsq (fun x hx => hδ.trans_le (hs x hx))
    hp hl.continuousOn
  have hKfin : IsFiniteMeasure (μ.restrict K) :=
    isFiniteMeasure_restrict.mpr hk.measure_lt_top.ne
  have hEfin : IsFiniteMeasure (μ.restrict E) :=
    isFiniteMeasure_restrict.mpr (hmass ▸ hk.measure_lt_top.ne)
  have hsour : ∀ᵐ t ∂(μ.restrict K).map (slope F u δ), ‖t‖ ≤ C := by
    apply (ae_map_iff hmeas (measurableSet_le measurable_norm measurable_const)).mpr
    exact (ae_restrict_mem hk.measurableSet).mono hC
  have htar := (ae_restrict_mem (μ := μ) he).mono hR
  refine ⟨C, φ, Φ, ψ, H, U, hf, hLf, hg, ?_, ?_, ?_, h⟩
  · filter_upwards [ae_restrict_mem hk.measurableSet, h.slope] with x hx hx'
    exact symmetric_support_derivative hc hint hg hx hx'.1
  · exact optimal_of_inverse hsour htar h.forward.1 h.forward.2.continuous
      (differentiable_ac μ h.source Φ h.forward.1) (gradient_measurable ψ)
      h.forward_push h.backward_push h.right
  · exact optimal_of_inverse htar hsour h.backward.1 h.backward.2.continuous
      (differentiable_ac μ restrict_le_self.absolutelyContinuous ψ h.backward.1) (gradient_measurable Φ)
      h.backward_push h.forward_push h.left

end Crossing.Jacobian
