module

public import OAI.Analysis.BiholderTransport.Contact.Subgradient

@[expose] public section

/-! A restricted dual potential for the inverse transport map of §5. -/
open Set OAI.WeakMTWTransport
open scoped NNReal
namespace Crossing.Alex

/-- On the differentiability graph over a bounded set of slopes, reversing
the two coordinates yields subgradients of a globally Lipschitz convex potential.
The set of slopes need not be closed, convex, or measurable. -/
theorem restricted_conjugate {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] {φ : X → ℝ} {P : Set X} {C : ℝ≥0}
    (hc : ConvexOn ℝ univ φ) (hn : P.Nonempty) (hb : ∀ u ∈ P, ‖u‖ ≤ C) :
    ∃ ψ : X → ℝ, ConvexOn ℝ univ ψ ∧ LipschitzWith C ψ ∧
      ∀ u ∈ P, DifferentiableAt ℝ φ u → IsSubgradientOn ψ univ (gradient φ u) u := by
  classical
  let : Nonempty P := hn.to_subtype
  let L (u : P) (y : X) := inner ℝ (u : X) y - φ u
  have htouch (u : P) (hd : DifferentiableAt ℝ φ u) (v : P) :
      L v (gradient φ u) ≤ L u (gradient φ u) := by
    have hs : IsSubgradientOn φ univ u (gradient φ u) :=
      ConvexProximal.gradient_subgradient hc hd.hasFDerivAt
    have h := hs v (mem_univ _)
    rw [inner_sub_right, real_inner_comm (v : X), real_inner_comm (u : X)] at h
    unfold L
    linarith only [h]
  have hdiff (u : P) (y z : X) : L u y ≤ L u z + C * dist y z := by
    have hi : inner ℝ (u : X) (y-z) ≤ C * ‖y-z‖ :=
      (le_abs_self _).trans ((abs_real_inner_le_norm (u : X) (y-z)).trans
        (mul_le_mul_of_nonneg_right (hb u u.property) (norm_nonneg _)))
    rw [inner_sub_right] at hi
    rw [dist_eq_norm]
    unfold L
    linarith only [hi]
  -- A single contact bounds all the supporting planes at one point.
  by_cases he : ∃ u : P, DifferentiableAt ℝ φ u
  · obtain ⟨a, ha⟩ := he
    have hbd (y : X) : BddAbove (range fun u : P => L u y) := by
      refine ⟨L a (gradient φ a) + C * dist y (gradient φ a), ?_⟩
      rintro _ ⟨v, rfl⟩
      exact (hdiff v y (gradient φ a)).trans (add_le_add (htouch a ha v) le_rfl)
    let ψ (y : X) := ⨆ u : P, L u y
    have hle (u : P) (y : X) : L u y ≤ ψ y := le_ciSup (hbd y) u
    refine ⟨ψ, ⟨convex_univ, ?_⟩, ?_, ?_⟩
    · intro y _ z _ s t hs ht hst
      refine ciSup_le fun u => ?_
      simp only [smul_eq_mul]
      calc
        L u (s • y + t • z) = s * L u y + t * L u z := by
          unfold L
          rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
          linarith only [congrArg (fun r : ℝ => r * φ u) hst]
        _ ≤ s * ψ y + t * ψ z := add_le_add
          (mul_le_mul_of_nonneg_left (hle u y) hs) (mul_le_mul_of_nonneg_left (hle u z) ht)
    · apply LipschitzWith.of_le_add_mul C
      intro y z
      exact ciSup_le fun u => (hdiff u y z).trans (add_le_add (hle u z) le_rfl)
    · intro u hu hd y _
      let v : P := ⟨u, hu⟩
      have heq : ψ (gradient φ u) ≤ L v (gradient φ u) := ciSup_le (htouch v hd)
      calc
        ψ (gradient φ u) + inner ℝ u (y - gradient φ u)
            ≤ L v (gradient φ u) + inner ℝ u (y - gradient φ u) := add_le_add heq le_rfl
        _ = L v y := by
          simp only [L, v, inner_sub_right]
          ring
        _ ≤ ψ y := hle v y
  · -- There is no graph point to match.
    refine ⟨fun _ => 0, ⟨convex_univ, ?_⟩, ?_, ?_⟩
    · intros
      simp
    · apply LipschitzWith.of_le_add_mul C
      intro y z
      exact le_add_of_nonneg_right (mul_nonneg C.coe_nonneg dist_nonneg)
    · intro u hu hd
      exact (he ⟨⟨u, hu⟩, hd⟩).elim

end Crossing.Alex
