module

public import Crossing.Papers.EuclideanShape
public import Frontier.RankComparison
public import Frontier.GlobalDrops

@[expose] public section

/-! Paper I, Theorem 1.2. The uniform chord modulus is a conclusion of
the original variational problem. No high-dimensional classical
boundary regularity or uniform convexity of the potential is assumed. -/

open Set MeasureTheory
noncomputable section
namespace Crossing.Papers.EuclideanDrops
open Crossing.Contact
variable {n : ℕ} {v : ℝ} {g : Model.X n → ℝ}

theorem shape {K : Set (Model.X n)}
    (hn : 2 ≤ n) (hv : 0 < v) (hg : Model.potential g)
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
  obtain ⟨b,hb,hq⟩ := convex_min_quadratic_support hn hv hg (convexMin_of_body_minimizer hk hm)
  exact shape_of_quadratic_support hn hv hg hk hm hb hq

/-- Existence and the two sharp inequalities on one body, with one
constant chosen before any competitor or exponent. -/
theorem exists_sharp_shape (hn : 2 ≤ n) (hv : 0 < v) (hg : Model.potential g) :
    ∃ K : Set (Model.X n), Model.body K ∧ Model.minimizer g v K ∧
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
  obtain ⟨K,hm,_⟩ := exists_convex_min (by omega : 1 ≤ n) hv hg
  have hK := convex_min_global hn hv hg hm
  exact ⟨K,hm.1,hK,shape hn hv hg hm.1 hK⟩

end Crossing.Papers.EuclideanDrops
end
