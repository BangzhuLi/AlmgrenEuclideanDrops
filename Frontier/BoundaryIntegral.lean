module

public import Frontier.BoundaryAtlas

@[expose] public section

/-! Boundary integrals of the stress remainder and the scalar normal factor. -/

open MeasureTheory Set
open scoped ENNReal

namespace Crossing.Contact

private theorem boundary_centered_bound {X : Type*} [MeasurableSpace X] {σ : Measure X}
    {S : Set X} {g : X → ℝ} {m R : ℝ} (hσ : σ S < ∞)
    (hg : ∀ x ∈ S, |g x - m| ≤ R) (hI : IntegrableOn g S σ) :
    |(∫ x in S, g x ∂σ) - (σ S).toReal * m| ≤ (σ S).toReal * R := by
  have hm : IntegrableOn (fun _ => m) S σ := integrableOn_const hσ.ne
  have hb : ‖∫ x in S, g x - m ∂σ‖ ≤ R * σ.real S :=
    norm_setIntegral_le_of_norm_le_const hσ fun x hx => by
      rw [Real.norm_eq_abs]
      exact hg x hx
  rw [integral_sub hI hm, setIntegral_const, smul_eq_mul, Real.norm_eq_abs, mul_comm R] at hb
  exact hb

/-- The weighted surface mass differs from the surface mass by order δ². -/
theorem boundary_mass_bound {X : Type*} [MeasurableSpace X] {S : Set X} {σ : Measure X}
    {β : X → ℝ} {C δ : ℝ} (hσ : σ S < ∞)
    (hβ : ∀ x ∈ S, |1 - β x| ≤ C * δ^2) (hI : IntegrableOn β S σ) :
    |(∫ x in S, β x ∂σ) - (σ S).toReal| ≤ (σ S).toReal * (C * δ^2) := by
  have h : ∀ x ∈ S, |β x - 1| ≤ C * δ^2 := fun x hx => (abs_sub_comm _ _).trans_le (hβ x hx)
  simpa only [mul_one] using boundary_centered_bound hσ h hI

/-- The integrated boundary flux error is quadratic in the regularization.
The test vector field can depend on the regularization parameter. -/
theorem boundary_integral_bound {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [MeasurableSpace X] {S : Set X} {σ : Measure X} {η ξ N : X → X} {β g : X → ℝ}
    {s A B C M Q δ : ℝ} (hσ : σ S < ∞)
    (hs : |s| ≤ A * δ^2) (hη : ∀ x ∈ S, ‖η x‖ ≤ B * δ^2)
    (hβ : ∀ x ∈ S, |1 - β x| ≤ C * δ^2) (hn : ∀ x ∈ S, ‖N x‖ = 1)
    (hg : ∀ x ∈ S, |g x| ≤ M) (hξ : ∀ x ∈ S, ‖ξ x‖ ≤ Q)
    (hI : IntegrableOn (fun x => inner ℝ (η x) (ξ x) +
      ((1 - β x) * g x + s) * inner ℝ (N x) (ξ x)) S σ) :
    |∫ x in S, inner ℝ (η x) (ξ x) +
      ((1 - β x) * g x + s) * inner ℝ (N x) (ξ x) ∂σ| ≤
      (σ S).toReal * ((B + C * M + A) * δ^2 * Q) := by
  suffices hb : ∀ x ∈ S, |inner ℝ (η x) (ξ x) +
      ((1 - β x) * g x + s) * inner ℝ (N x) (ξ x) - 0| ≤ (B + C * M + A) * δ^2 * Q by
    simpa only [mul_zero, sub_zero] using boundary_centered_bound hσ hb hI
  intro x hx
  have ht : |inner ℝ (η x) (ξ x)| ≤ B * δ^2 * Q :=
    (abs_real_inner_le_norm _ _).trans
      (mul_le_mul (hη x hx) (hξ x hx) (norm_nonneg _) ((norm_nonneg _).trans (hη x hx)))
  have hq : |inner ℝ (N x) (ξ x)| ≤ Q := by
    have h := abs_real_inner_le_norm (N x) (ξ x)
    rw [hn x hx, one_mul] at h
    exact h.trans (hξ x hx)
  have hcoeff : |(1 - β x) * g x + s| ≤ C * δ^2 * M + A * δ^2 := by
    apply (abs_add_le _ _).trans
    rw [abs_mul]
    exact add_le_add
      (mul_le_mul (hβ x hx) (hg x hx) (abs_nonneg _) ((abs_nonneg _).trans (hβ x hx))) hs
  rw [sub_zero]
  apply (abs_add_le _ _).trans
  rw [abs_mul]
  refine (add_le_add ht
    (mul_le_mul hcoeff hq (abs_nonneg _) ((abs_nonneg _).trans hcoeff))).trans_eq ?_
  ring

end Crossing.Contact

