import Crossing.Papers.EuclideanClassical
import Crossing.Papers.EuclideanSharp

/-! Original Euclidean theorem. Both the shape estimate and the uniform
transport estimate concern the very same body chosen before all targets. -/
open Set MeasureTheory
open scoped ContDiff ENNReal
noncomputable section
namespace Crossing.Papers.EuclideanDrops
open Crossing.Contact

theorem measurable_uniform_cost {n : ℕ} (hn : 2 ≤ n) {v : ℝ} (hv : 0 < v)
    {g : Model.X n → ℝ} {K : Set (Model.X n)} (hk : Model.body K)
    (hm : Model.minimizer g v K) {m : ℝ} (hu : Model.uniform g m)
    {E : Set (Model.X n)} (he : MeasurableSet E) (hvol : volume E = ENNReal.ofReal v) :
    Model.profile g v + ((ENNReal.ofReal (m / 2) * Model.squareCost K E : ℝ≥0∞) :
      EReal) ≤ Model.energy g E := by
  by_cases ht : Model.energy g E = ⊤
  · rw [ht]
    exact le_top
  exact uniform_global_square hn hv hu hk hm ⟨hv,
    ⟨he,perimeter_lt_top_of_energy_lt_top (lt_top_iff_ne_top.mpr ht)⟩,hvol⟩

theorem quantitative_drops (n : ℕ) : Model.quantitativeDrops n := by
  intro hn g m v K hu hv hk hm
  have hg := uniform_potential hu
  have hc := convexMin_of_body_minimizer hk hm
  obtain ⟨C,hC,_,hE,_⟩ := shape hn hv hg hk hm
  exact ⟨⟨_,convex_min_stationary hn hv hg hc hu.2.1⟩,C,hC,fun E he =>
    ⟨uniform_global_square hn hv hu hk hm he,hE E he.2.1.1 he.2.2⟩⟩

theorem euclidean_drops {n : ℕ} (hn : 2 ≤ n) {v : ℝ} (hv : 0 < v)
    {g : Model.X n → ℝ} (hg : Model.potential g) :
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
            Model.gap g K E < c * Real.rpow (Model.asymmetry K E) p := by
  obtain ⟨K,hk,hm,hI,hE,hF,hU,hB⟩ := drops hn hv hg
  exact ⟨K,hk,hm,hI,hE,hF,hU,hB,fun _ hu _ hmeas hvol =>
    measurable_uniform_cost hn hv hk hm hu hmeas hvol,shape hn hv hg hk hm⟩

end Crossing.Papers.EuclideanDrops
end
