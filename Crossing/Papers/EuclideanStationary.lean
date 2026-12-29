module

public import Frontier.StationaryMaps

@[expose] public section

/-! Paper I, Theorem 1.4. Couplings for bounded sets, and a pair
of inverse maps modulo null sets retaining a positive quadratic rate
for every finite-first-moment target. -/
open Set MeasureTheory
open scoped ContDiff
noncomputable section
namespace Crossing.Papers.EuclideanDrops
open Crossing.Contact
variable {n : ℕ} {K : Set (Model.X n)} {g : Model.X n → ℝ} {a : ℝ}

theorem stationary (hn : 2 ≤ n) (hg : ContDiff ℝ 2 g)
    (hc : ConvexOn ℝ univ g) (h : StationaryGeometry g K a) :
    (∀ E, Bornology.IsBounded E → Model.finitePerimeter E → volume E = volume K →
      ∃ π, Model.coupling K E π ∧ Integrable (Model.linearCost g) π ∧
        0 ≤ (Model.perimeter E).toReal - (Model.perimeter K).toReal +
          (∫ z, Model.linearCost g z ∂π)) ∧
    ∃ C : ℝ, 0 < C ∧ ∀ E, Model.finitePerimeter E → volume E = volume K →
      IntegrableOn id E → C * (Model.asymmetry K E)^2 ≤ Model.gap g K E ∧
      ∃ T S : Model.X n → Model.X n, Measurable T ∧ Measurable S ∧
      MapsTo T K E ∧ MapsTo S E K ∧
      (volume.restrict K).map T = volume.restrict E ∧
      (volume.restrict E).map S = volume.restrict K ∧
      (∀ᵐ x ∂volume.restrict K, S (T x) = x) ∧
      (∀ᵐ y ∂volume.restrict E, T (S y) = y) ∧
      IntegrableOn (fun x => inner ℝ (gradient g x) (T x - x)) K ∧
      (let D := (Model.perimeter E).toReal - (Model.perimeter K).toReal +
         (∫ x in K, inner ℝ (gradient g x) (T x - x))
       0 ≤ D ∧ C * (Model.asymmetry K E)^2 ≤ D ∧ D ≤ Model.gap g K E) := by
  constructor
  · intro E hb hf hm
    exact comparison_from_stationary_geometry (by omega) hg
      (hc.subset (subset_univ K) h.1.2.1) h hb hf hm
  obtain ⟨C,hC,hr⟩ := stationary_square_map hn hg hc h
  refine ⟨C,hC,?_⟩
  intro E hf hm hi
  obtain ⟨T,S,hT,hS,ht,hs,h₁,h₂,h₃,h₄,hI,hlo,hhi⟩ := hr E hf hm hi
  exact ⟨hlo.trans hhi,T,S,hT,hS,ht,hs,h₁,h₂,h₃,h₄,hI,
    (mul_nonneg hC.le (sq_nonneg _)).trans hlo,hlo,hhi⟩

end Crossing.Papers.EuclideanDrops
end
