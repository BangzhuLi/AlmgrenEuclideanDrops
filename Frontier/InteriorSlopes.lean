module

public import Frontier.SlopeQuantile
public import Frontier.SlopeTight
public import Frontier.DirectionMass

@[expose] public section

/-! Uniform interior slopes for moving source and target. -/
open Set Filter MeasureTheory Metric
open MeasureTheory.Measure
open scoped Topology ContDiff NNReal ENNReal Pointwise
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K : Set (Model.X n)} {p u x : Model.X n} {r t b : ℝ}
variable {g : Model.X n → ℝ} {v a : ℝ}

variable {E A C D : Set (Model.X n)} {q : Model.X n} {ε R ρ : ℝ}

open Crossing.Jacobian

/-- The same neighborhood and bound work for all transported potentials
and all bounded repairs of a target that keep a fixed central part.
Only the source inradius and outer bound enter. -/
theorem interior_slopes_of_push (hn : 2 ≤ n) (hE : MeasurableSet E)
    {y : Model.X n} (hy : y ∈ interior (convexHull ℝ (volume.restrict E).support))
    (R : ℝ) (hr : 0 < r) :
    ∃ d T B : ℝ, 0 < d ∧ 0 < T ∧ 0 < B ∧
      ∀ (A S : Set (Model.X n)) (c : Model.X n) (f : Model.X n → Model.X n)
        (δ : ℝ) (ψ : Model.X n → ℝ) {L C : ℝ≥0},
      E ∩ closedBall 0 T ⊆ A → Model.body S → closedBall c r ⊆ S → S ⊆ closedBall 0 R →
      Supports (envelope S) f S → LipschitzOnWith L f S → 0 < δ →
      ConvexOn ℝ univ ψ → LipschitzWith C ψ →
      (volume.restrict A).map (gradient ψ) =
        (volume.restrict S).map (slope (envelope S) f δ) →
      ∀ x ∈ ball y d, ∀ w : Model.X n, (∀ z, ψ x + inner ℝ w (z-x) ≤ ψ z) → ‖w‖ ≤ B := by
  obtain ⟨σ,η,T,hσ,hη,hT,hm⟩ := exists_directional_mass hn hE hy
  obtain ⟨M,hM,ht⟩ := envelope_slope_map_tight n R hr hη
  refine ⟨σ/2,T,M * (T + ‖y‖ + σ/2) / (σ/2),half_pos hσ,hT,by positivity,?_⟩
  intro A S c f δ ψ L C hsub hS hin hout hs hl hδ hc hLip hp x hx w hw
  refine subgradient_bound_of_directional_mass hσ hT hM.le hm hsub hc hLip ?_ hx hw
  have hh := ht S c f hS.1 hS.2.1 hin hout hs hl δ hδ
  rw [← hp,Measure.map_apply (Crossing.Alex.gradient_measurable ψ)
    measurableSet_closedBall.compl] at hh
  exact (measure_mono (show {z | M < ‖gradient ψ z‖} ⊆
    (gradient ψ) ⁻¹' (closedBall (0 : Model.X n) M)ᶜ by
      intro z hz
      simpa [mem_closedBall] using (show M < ‖gradient ψ z‖ from hz))).trans hh


end Crossing.Contact
end
