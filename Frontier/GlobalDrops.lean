module

public import Frontier.GlobalBregman
public import Frontier.SharpCoefficient
public import Frontier.SquareCost

@[expose] public section

/-! Global consequences without a smoothness or growth-rate assumption on the potential. -/
open Set Filter MeasureTheory Metric
open MeasureTheory.Measure
open scoped Topology ContDiff NNReal ENNReal Pointwise
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K : Set (Model.X n)} {p u x : Model.X n} {r t b : ℝ}
variable {g : Model.X n → ℝ} {v a : ℝ}

variable {E A C D : Set (Model.X n)} {q : Model.X n} {ε R ρ : ℝ}

/-- The existence, comparison, translation sufficiency and strict uniqueness
parts of T1. The reverse implication in the equality case is separate. -/
theorem exists_global_drops (hn : 2 ≤ n) (hv : 0 < v) (hg : Model.potential g) :
    ∃ K : Set (Model.X n), Model.body K ∧ Model.minimizer g v K ∧
      (∀ E, Model.adm v E →
        Model.energy g K + (Model.bregman g K E : EReal) ≤ Model.energy g E ∧
        (Model.translate K E →
          Model.energy g K + (Model.bregman g K E : EReal) = Model.energy g E)) ∧
      (StrictConvexOn ℝ univ g → ∀ E, Model.minimizer g v E → E =ᵐ[volume] K) := by
  have hd : 1 ≤ n := by omega
  obtain ⟨K,hm,_⟩ := exists_convex_min hd hv hg
  exact ⟨K,hm.1,convex_min_global hn hv hg hm,fun _ he =>
    ⟨convex_min_bregman hn hv hg hm he, convex_min_translate_equality hd hv hg hm⟩,
    fun hs _ he => strict_global_unique hn hv hg hm hs he⟩

/-- Euclidean Almgren convexity and uniqueness modulo null sets in the
strictly convex coercive case, at every positive volume. -/
theorem strict_almgren (hn : 2 ≤ n) (hv : 0 < v) (hg : Model.potential g)
    (hs : StrictConvexOn ℝ univ g) :
    ∃ K : Set (Model.X n), Model.body K ∧ Model.minimizer g v K ∧
      ∀ E, Model.minimizer g v E → E =ᵐ[volume] K := by
  obtain ⟨K,hk,hm,_,hu⟩ := exists_global_drops hn hv hg
  exact ⟨K,hk,hm,hu hs⟩

/-- The profile form of the squared transport bound, with the original
mass and a globally optimal convex body. -/
theorem uniform_global_square (hn : 2 ≤ n) (hv : 0 < v) {m : ℝ}
    (hg : Model.uniform g m) (hk : Model.body K) (hm : Model.minimizer g v K)
    (he : Model.adm v E) :
    Model.profile g v + ((ENNReal.ofReal (m / 2) * Model.squareCost K E : ENNReal) :
      EReal) ≤ Model.energy g E := by
  have hp := uniform_potential hg
  have hc : Model.convexMin g v K := by
    refine ⟨hk,hm.1.2.2,?_⟩
    intro F hF hvF
    by_cases ht : Model.energy g F = ⊤
    · rw [ht]
      exact le_top
    exact hm.2.2.2 _ ⟨hv,⟨hF.1.measurableSet,
      perimeter_lt_top_of_energy_lt_top (lt_top_iff_ne_top.mpr ht)⟩,hvF⟩
  rw [minimizer_profile hm]
  exact (add_le_add (le_refl _) (EReal.coe_ennreal_le_coe_ennreal_iff.mpr
    (squareCost_le_bregman hg K E))).trans (convex_min_bregman hn hv hp hc he)

/-- Uniform sharpness for every dimension, modulus and volume in T1. -/
theorem sharp_coefficient (n : ℕ) : Model.sharpCoefficient n := by
  intro hn
  exact sharp_coefficient_of_global (fun hv hg hm => convex_min_global hn hv hg hm) hn


end Crossing.Contact
end
