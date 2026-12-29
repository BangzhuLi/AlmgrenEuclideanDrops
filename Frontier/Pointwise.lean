module

public import Frontier.PairSpectrum

@[expose] public section

open LiMath.Geometry.StressMetric
noncomputable section
namespace Crossing.MetricOT
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X]

/-- L is the derivative of the normal, D the derivative in slope space.
The scalar regularization allowance a enters only through the trace upper
bound. The conclusion holds simultaneously for all admissible shifts. -/
def Pointwise (G H U L D : Module.End ℝ X) (b : ℝ) : Prop :=
  let M := H * G
  0 < b ∧ Lower G L b ∧ D * G = L ∧
  ∃ S R N : Module.End ℝ X,
    S.IsSymmetric ∧ (∀ x, x ≠ 0 → 0 < inner ℝ (S x) x) ∧
    S * S = G ∧ S * R = 1 ∧ R * S = 1 ∧
    M * N = 1 ∧ N * M = 1 ∧ G * N = U ∧
    D * U = L * N ∧
    (S * M * R).IsSymmetric ∧ (∀ x, x ≠ 0 → 0 < inner ℝ ((S * M * R) x) x) ∧
    (S * L * R).IsSymmetric ∧ (∀ x, b * ‖x‖^2 ≤ inner ℝ ((S * L * R) x) x) ∧
    ∀ f a : ℝ, LinearMap.trace ℝ X L - b ≤ f + a →
      let c := f - LinearMap.trace ℝ X L + a
      (∀ v, 0 ≤ inner ℝ ((S * (L + c • (1 : Module.End ℝ X)) * R) v) v) ∧
      TraceBounds M N L b c ∧
      b * (LinearMap.trace ℝ X N - Module.finrank ℝ X) ≤ loss M N L c

omit [FiniteDimensional ℝ X] in
theorem pointwise_of_spectral {G H U L D : Module.End ℝ X} {b : ℝ}
    (h : SpectralPair G H U) (hD : D.IsSymmetric) (he : D * G = L)
    (hl : Lower G L b) (hb : 0 < b) : Pointwise G H U L D b := by
  obtain ⟨S, R, N, e, w, hs, hp, hg, hsr, hrs, _, hn, hm, hu, _, _, _,
    hsym, _, hpos, _, _, _, _, _, hcomp⟩ := h
  have hsymL : (S * L * R).IsSymmetric := by
    rw [← he]
    exact conjugate_symmetric hs hg hsr hD
  have hdu : D * U = L * N := by rw [← hu, ← mul_assoc, he]
  refine ⟨hb, hl, he, S, R, N, hs, hp, hg, hsr, hrs, hm, hn, hu, hdu, hsym,
    hpos, hsymL, conjugate_lower hl hs hg hsr, ?_⟩
  intro f a ht c
  have hc : 0 ≤ b + c := by unfold c; linarith
  obtain ⟨_, hstress, ht', _⟩ := hcomp L b c hl hb hc
  exact ⟨hstress, ht', (le_add_of_nonneg_right ht'.forward).trans ht'.combined⟩

end Crossing.MetricOT

