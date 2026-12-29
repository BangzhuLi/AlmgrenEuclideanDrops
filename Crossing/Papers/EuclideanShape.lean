module

public import Frontier.PlaneRate
public import Frontier.ProfileTransfer
public import Frontier.LocalShear
public import Frontier.MeasurableDrops

@[expose] public section

/-! Paper I, v1 Theorem 1.2. Same constant in both inequalities.
The local obstruction applies simultaneously to both with the given
smaller exponent, for competitors that are themselves convex bodies. -/
open Set MeasureTheory
noncomputable section
namespace Crossing.Papers.EuclideanDrops
open Crossing.Contact
variable {n : ℕ} {v : ℝ}

/-- In higher dimension this endpoint retains the chord hypothesis. -/
theorem shape_of_quadratic_support {g : Model.X n → ℝ} {K : Set (Model.X n)}
    (hn : 2 ≤ n) (hv : 0 < v) (hg : Model.potential g)
    (hk : Model.body K) (hm : Model.minimizer g v K)
    {b : ℝ} (hb : 0 < b) (hq : QuadraticSupport K b) :
    ∃ C : ℝ, 0 < C ∧
      (∀ E, Model.adm v E → IntegrableOn id E volume →
        C * (Model.asymmetry K E)^2 ≤ Model.gap g K E) ∧
      (∀ E, MeasurableSet E → volume E = ENNReal.ofReal v →
        Model.energy g K + (Model.bregman g K E : EReal) +
          ((C * (Model.asymmetry K E)^2 : ℝ) : EReal) ≤ Model.energy g E) ∧
      ∀ p c ε : ℝ, 0 < p → p < 2 → 0 < c → 0 < ε →
        ∃ E, Model.body E ∧ Model.adm v E ∧ volume.real (symmDiff E K) < ε ∧ IntegrableOn id E volume ∧
          Model.energy g E < ⊤ ∧ 0 < Model.asymmetry K E ∧
          Model.energy g E < Model.energy g K + (Model.bregman g K E : EReal) +
            ((c * Real.rpow (Model.asymmetry K E) p : ℝ) : EReal) ∧
          Model.gap g K E < c * Real.rpow (Model.asymmetry K E) p := by
  obtain ⟨C,hC,he⟩ :=
    square_rate_of_quadratic_support hn hv hg (convexMin_of_body_minimizer hk hm) hb hq
  exact ⟨C,hC,(measurable_energy_iff_first_moment_gap hn hv hg hk hm.1.2.2).mp he,he,
    fun _ _ _ hp hp2 hc hε => local_sharp_asymmetry_exponent hn hg hk hm hp hp2 hc hε⟩

/-- In the plane no separate regularity or curvature hypothesis remains. -/
theorem shape_plane {g : Model.X 2 → ℝ} {K : Set (Model.X 2)}
    (hv : 0 < v) (hg : Model.potential g)
    (hk : Model.body K) (hm : Model.minimizer g v K) :
    ∃ C : ℝ, 0 < C ∧
      (∀ E, Model.adm v E → IntegrableOn id E volume →
        C * (Model.asymmetry K E)^2 ≤ Model.gap g K E) ∧
      (∀ E, MeasurableSet E → volume E = ENNReal.ofReal v →
        Model.energy g K + (Model.bregman g K E : EReal) +
          ((C * (Model.asymmetry K E)^2 : ℝ) : EReal) ≤ Model.energy g E) ∧
      ∀ p c ε : ℝ, 0 < p → p < 2 → 0 < c → 0 < ε →
        ∃ E, Model.body E ∧ Model.adm v E ∧ volume.real (symmDiff E K) < ε ∧ IntegrableOn id E volume ∧
          Model.energy g E < ⊤ ∧ 0 < Model.asymmetry K E ∧
          Model.energy g E < Model.energy g K + (Model.bregman g K E : EReal) +
            ((c * Real.rpow (Model.asymmetry K E) p : ℝ) : EReal) ∧
          Model.gap g K E < c * Real.rpow (Model.asymmetry K E) p := by
  obtain ⟨C,hC,he⟩ := plane_square_rate hv hg (convexMin_of_body_minimizer hk hm)
  exact ⟨C,hC,(measurable_energy_iff_first_moment_gap (by decide) hv hg hk hm.1.2.2).mp he,he,
    fun _ _ _ hp hp2 hc hε =>
      local_sharp_asymmetry_exponent (by decide) hg hk hm hp hp2 hc hε⟩

end Crossing.Papers.EuclideanDrops
end
