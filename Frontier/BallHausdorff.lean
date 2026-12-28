import LiMath.Measure.BallHausdorff

/-! Power growth on small closed balls gives absolute continuity with respect to
Hausdorff measure. Neither the common-radius strata nor the tested sets need to
be measurable. The argument also covers exponent zero and singleton sets. -/

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal

namespace Crossing.Contact

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {d : ℕ}

/-- The growth bound is imposed only at centres in S. We compare the original
measure on balls, then restrict the set being measured. -/
theorem measure_inter_le_hausdorff_of_closedBall_bound
    {S : Set X} {C ρ : ℝ} (hC : 0 < C) (hρ : 0 < ρ)
    (h : ∀ x ∈ S, ∀ r : ℝ, 0 < r → r < ρ → μ.real (closedBall x r) ≤ C * r ^ d)
    (T : Set X) :
    μ (T ∩ S) ≤ ENNReal.ofReal C * Measure.hausdorffMeasure (d : ℝ) T :=
  LiMath.Measure.BallHausdorff.measure_inter_le_hausdorff_of_closedBall_bound hC hρ h T

/-- Finite upper power growth almost everywhere, with both coefficient and
cutoff depending on the centre, suffices for absolute continuity. -/
theorem absolutelyContinuous_hausdorff_of_ae_closedBall_bound
    (hμ : ∀ᵐ x ∂μ, ∃ C : ℝ, 0 < C ∧ ∀ᶠ r in 𝓝[>] (0 : ℝ),
      μ.real (closedBall x r) ≤ C * r ^ d) :
    μ ≪ Measure.hausdorffMeasure (d : ℝ) :=
  LiMath.Measure.BallHausdorff.absolutelyContinuous_hausdorff_of_ae_closedBall_bound hμ

end Crossing.Contact
