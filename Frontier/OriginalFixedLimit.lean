import Frontier.StationaryPair
import Frontier.JointLimits

/-! Paper I §6, the original inverse deficit along a single subsequence. -/
open Set MeasureTheory Filter LiMath.Analysis
open scoped Topology ENNReal NNReal
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian Crossing.Alex
variable {n : ℕ} {K E : Set (Model.X n)} {g k : Model.X n → ℝ}
  {v R : ℝ} {f : ℕ → Model.X n → ℝ} {S : ℕ → Set (Model.X n)} {χ : ℕ → ℕ}

/-- The source slopes are fixed before choosing the target. Existence
and the assertion for every choice of true paired jets are separate. -/
def OriginalFixedLimit (g : Model.X n → ℝ) (K E : Set (Model.X n))
    (f : ℕ → Model.X n → ℝ) (S : ℕ → Set (Model.X n))
    (u : ℕ → Model.X n → Model.X n) : Prop :=
  let p := fun j => slope (envelope (S j)) (u j) 0
  (∃ (φ : ℕ → Model.X n → ℝ) (H U : ℕ → Model.X n → Model.X n →L[ℝ] Model.X n),
    ∀ j, ZeroScalePair (S j) E (p j) (φ j) (H j) (U j)) ∧
  ∀ (φ : ℕ → Model.X n → ℝ) (H U : ℕ → Model.X n → Model.X n →L[ℝ] Model.X n),
    (∀ j, ZeroScalePair (S j) E (p j) (φ j) (H j) (U j)) →
    (∀ j, OriginalDeficit (f j) (S j) E (u j) (φ j) (H j) (U j) ∧
      InversePassage E (dualValue (φ j)) (U j)) ∧
    limsup (fun j => graphDeficit (f j) (S j) E (gradient (φ j) ∘ p j)) atTop ≤
      Model.gap g K E

theorem FixedTargetLimit.original (h : FixedTargetLimit g K E f S)
    {u : ℕ → Model.X n → Model.X n} (hu : ∀ j, AdmitsOriginalPair (f j) (S j) (u j))
    (he : Model.finitePerimeter E) (hm : ∀ j, volume E = volume (S j))
    (hi : IntegrableOn id E) :
    OriginalFixedLimit g K E f S u := by
  have h₁ (j : ℕ) := (hu j).2 E he (hm j)
  constructor
  · choose φ H U hjet using fun j => (h₁ j).1
    exact ⟨φ,H,U,hjet⟩
  intro φ H U hjet
  constructor
  · intro j
    have h₂ := (h₁ j).2.2 _ _ _ (hjet j)
    exact ⟨h₂.2 hi,h₂.1⟩
  exact h.graphs _ (fun j => (gradient_measurable _).comp_aemeasurable (hu j).1)
    (fun j => (hjet j).push)

theorem SelectedBodies.original_pairs (h : SelectedBodies g v f S χ K R)
    (hn : 2 ≤ n) (hg : Model.potential g) :
    ∃ (L : ℕ → ℝ≥0) (u : ℕ → Model.X n → Model.X n),
      (∀ j, LipschitzOnWith (L j) (u j) (S (χ j)) ∧
        Supports (envelope (S (χ j))) (u j) (S (χ j)) ∧
        AdmitsOriginalPair (f (χ j)) (S (χ j)) (u j)) ∧
      ∀ E, Model.finitePerimeter E → volume E = ENNReal.ofReal v → IntegrableOn id E →
        FixedTargetLimit g K E (f ∘ χ) (S ∘ χ) ∧ OriginalFixedLimit g K E (f ∘ χ) (S ∘ χ) u := by
  have hd (j) := stationary_original_pair (by omega : 1 ≤ n)
    (stationary_geometry (h.approximants (χ j)).2)
    ((h.smoothing.uniform (χ j)).2.1.of_le (by norm_num))
    ((uniform_convex (h.smoothing.uniform (χ j))).subset (subset_univ _)
      (h.approximants (χ j)).1.1.2.1)
  choose L u hL hu hp using hd
  refine ⟨L,u,fun j => ⟨hL j,hu j,hp j⟩,?_⟩
  intro F he hm hi
  have h₀ := h.fixed_target hg he hm hi
  exact ⟨h₀,h₀.original hp he (fun j => hm.trans (h.approximants (χ j)).1.2.1.symm) hi⟩

end Crossing.Contact
end
