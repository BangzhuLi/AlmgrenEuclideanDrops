import Crossing.Papers.EuclideanMain
import Frontier.EuclideanComparison

/-! R53, Euclidean theorems 1 and 2. The coefficient comparison is
uniform in the class, while the positive shape rate is per body. -/
open Set MeasureTheory
open scoped ContDiff ENNReal
noncomputable section
namespace Crossing.Papers.EuclideanDrops
open Crossing.Contact

theorem main (n : ℕ) :
    Model.sharpCoefficient n ∧
    (2 ≤ n → ∀ (g : Model.X n → ℝ) (v : ℝ), Model.potential g → 0 < v →
    ∃ K : Set (Model.X n), Model.body K ∧ Model.minimizer g v K ∧
      Model.profile g v = Model.energy g K ∧
      (∀ E, MeasurableSet E → volume E = ENNReal.ofReal v →
        Model.energy g K + (Model.bregman g K E : EReal) ≤ Model.energy g E ∧
        (Model.energy g E < ⊤ → (Model.energy g K + (Model.bregman g K E : EReal) =
          Model.energy g E ↔ Model.translate K E)) ∧
        (Model.minimizer g v E ↔
          ∃ a ∈ flatTranslations g K, E =ᵐ[volume] ((fun z => z+a) '' K))) ∧
      (0 ∈ flatTranslations g K ∧ Convex ℝ (flatTranslations g K) ∧
        IsClosed (flatTranslations g K) ∧ IsCompact (flatTranslations g K)) ∧
      (StrictConvexOn ℝ univ g → ∀ E, Model.minimizer g v E → E =ᵐ[volume] K) ∧
      dropBoundary g K ∧
      (∀ m, Model.uniform g m → ∀ E, MeasurableSet E → volume E = ENNReal.ofReal v →
        Model.profile g v + ((ENNReal.ofReal (m / 2) * Model.squareCost K E : ℝ≥0∞) :
          EReal) ≤ Model.energy g E) ∧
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
            Model.gap g K E < c * Real.rpow (Model.asymmetry K E) p) := by
  exact ⟨sharp_coefficient n,fun hn _ _ hg hv => euclidean_drops hn hv hg⟩

theorem euclidean_core (n : ℕ) :
    Model.comparison n ∧ Model.generalDrops n ∧ Model.candidate n ∧
    Model.quantitativeDrops n ∧ Model.sharpCoefficient n :=
  ⟨euclidean_comparison n,general_drops n,all_dim_candidate n,quantitative_drops n,
    sharp_coefficient n⟩

end Crossing.Papers.EuclideanDrops
end
