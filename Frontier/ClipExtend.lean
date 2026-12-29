module

public import Frontier.GaussStress

@[expose] public section

/-! Extension of a scalar factor while preserving both Lipschitz and range bounds. -/
open Set
open scoped NNReal

namespace Crossing.Contact

/-- Clip the McShane extension to the specified closed interval. -/
theorem clipped_extension {X : Type*} [PseudoMetricSpace X]
    {S : Set X} {β : X → ℝ} {L : ℝ≥0} {E : ℝ} (hE : 0 ≤ E)
    (hβ : ∀ x ∈ S, |1 - β x| ≤ E)
    (hL : ∀ x ∈ S, ∀ y ∈ S, |β x - β y| ≤ (L:ℝ) * dist x y) :
    ∃ F : X → ℝ, LipschitzWith L F ∧ (∀ x, |1 - F x| ≤ E) ∧ ∀ x ∈ S, F x = β x := by
  have hl : LipschitzOnWith L β S := LipschitzOnWith.of_dist_le_mul fun x hx y hy => by
    rw [Real.dist_eq]
    exact hL x hx y hy
  obtain ⟨g, hg, he⟩ := hl.extend_real
  refine ⟨_, (hg.min_const (1 + E)).const_max (1 - E), ?_, ?_⟩
  · intro x
    have hlo := le_max_left (1-E) (min (g x) (1+E))
    have hhi : max (1-E) (min (g x) (1+E)) ≤ 1+E :=
      max_le (by linarith only [hE]) (min_le_right _ _)
    exact abs_le.mpr ⟨by linarith only [hhi], by linarith only [hlo]⟩
  · intro x hx
    obtain ⟨hlow,hup⟩ := abs_le.mp (hβ x hx)
    rw [← he hx, min_eq_left (by linarith only [hlow]), max_eq_right (by linarith only [hup])]

end Crossing.Contact

