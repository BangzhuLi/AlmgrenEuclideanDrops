module

public import Frontier.MeasurableDrops
public import Frontier.GlobalDrops

@[expose] public section

/-! R53 E5. The body is chosen before the modulus or any competitor. -/
open Set MeasureTheory
open scoped ENNReal
noncomputable section
namespace Crossing.Papers.EuclideanDrops
open Crossing.Contact

theorem equality_at_modulus {n : ℕ} (hn : 2 ≤ n) {v : ℝ} (hv : 0 < v)
    {g : Model.X n → ℝ} (hg : Model.potential g) :
    ∃ K : Set (Model.X n), Model.body K ∧ Model.minimizer g v K ∧
      ∀ m : ℝ, 0 ≤ m → ConvexOn ℝ univ (modulusResidual g m (Model.center K)) →
        let A := flatTranslations (modulusResidual g m (Model.center K)) K
        (0 ∈ A ∧ Convex ℝ A ∧ IsClosed A ∧ (m = 0 → IsCompact A)) ∧
        ∀ E, MeasurableSet E → volume E = ENNReal.ofReal v →
          Model.profile g v + ((ENNReal.ofReal (m/2) * Model.squareCost K E : ℝ≥0∞) : EReal)
            ≤ Model.energy g E ∧
          (Model.energy g E < ⊤ →
            (Model.profile g v + ((ENNReal.ofReal (m/2) * Model.squareCost K E : ℝ≥0∞) : EReal)
              = Model.energy g E ↔
            ∃ a ∈ A, E =ᵐ[volume] ((fun z => z+a) '' K))) := by
  obtain ⟨K,hk,_⟩ := exists_convex_min (by omega : 1 ≤ n) hv hg
  have hmin := convex_min_global hn hv hg hk
  exact ⟨K,hk.1,hmin,fun _ hm hc =>
    ⟨modulus_flat_geometry hn hv hg hk hm hc,fun _ =>
      measurable_modulus_and_equality hn hg hk.1 hmin hm hc⟩⟩

/-- Theorem 1.3 for every minimizing body, including uniform optimality
at each fixed positive modulus, dimension and prescribed volume. -/
theorem quadratic_cost {n : ℕ} (hn : 2 ≤ n) {v : ℝ} (hv : 0 < v)
    {g : Model.X n → ℝ} (hg : Model.potential g)
    {K : Set (Model.X n)} (hk : Model.body K) (hK : Model.minimizer g v K)
    {m : ℝ} (hm : 0 < m) (hc : ConvexOn ℝ univ (modulusResidual g m (Model.center K))) :
    (∀ E, MeasurableSet E → volume E = ENNReal.ofReal v →
      Model.profile g v + ((ENNReal.ofReal (m/2) * Model.squareCost K E : ℝ≥0∞) : EReal)
        ≤ Model.energy g E ∧
      (Model.energy g E < ⊤ →
        (Model.profile g v + ((ENNReal.ofReal (m/2) * Model.squareCost K E : ℝ≥0∞) : EReal)
          = Model.energy g E ↔
        ∃ a ∈ flatTranslations (modulusResidual g m (Model.center K)) K,
          E =ᵐ[volume] ((fun z => z+a) '' K)))) ∧
    (∀ b : ℝ, m / 2 < b →
      ∃ (f : Model.X n → ℝ) (A F : Set (Model.X n)), Model.uniform f m ∧
        Model.body A ∧ Model.minimizer f v A ∧ Model.adm v F ∧
        Model.energy f F <
          Model.profile f v + ((ENNReal.ofReal b * Model.squareCost A F : ℝ≥0∞) : EReal)) :=
  ⟨fun _ => measurable_modulus_and_equality hn hg hk hK hm.le hc,
    fun b => sharp_coefficient n hn m v b hm hv⟩

end Crossing.Papers.EuclideanDrops
end
