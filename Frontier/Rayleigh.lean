module

public import Crossing.Spectral
public import LiMath.Geometry.Transport27
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.Tactic.Ring

@[expose] public section

/-! The weighted trace estimate on endomorphisms in a common orthonormal frame. -/
namespace Crossing.MetricOT
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

private theorem rayleigh_data {A N L : Module.End ℝ X} {b : ℝ} {ι : Type*} [Fintype ι]
    (e : OrthonormalBasis ι ℝ X) (w : ι → ℝ)
    (ha : ∀ i, A (e i) = w i • e i) (hn : N * A = 1)
    (hw : ∀ i, 0 < w i) (hl : ∀ x, b * ‖x‖^2 ≤ inner ℝ (L x) x) (c : ℝ) :
    LinearMap.trace ℝ X N = (∑ i, (w i)⁻¹) ∧
    LinearMap.trace ℝ X A = (∑ i, w i) ∧
    ∃ d : ι → ℝ, (∀ i, b ≤ d i) ∧ (∀ i, d i = inner ℝ (e i) (L (e i))) ∧
      LinearMap.trace ℝ X (L * (N-1)) +
        LinearMap.trace ℝ X ((L + c • (1 : Module.End ℝ X)) * (A-1)) =
        ∑ i, (d i * ((w i)⁻¹ - 1) + (d i + c) * (w i - 1)) := by
  classical
  have hnw (i : ι) : N (e i) = (w i)⁻¹ • e i := by
    have hi := LinearMap.congr_fun hn (e i)
    rw [Module.End.mul_apply, ha i, map_smul, Module.End.one_apply] at hi
    calc
      N (e i) = ((w i)⁻¹ * w i) • N (e i) := by rw [inv_mul_cancel₀ (hw i).ne', one_smul]
      _ = (w i)⁻¹ • e i := by rw [mul_smul, hi]
  have tr (B : Module.End ℝ X) :
      LinearMap.trace ℝ X B = ∑ i, inner ℝ (e i) (B (e i)) := by
    rw [LinearMap.trace_eq_matrix_trace ℝ e.toBasis B]
    simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply,
      e.coe_toBasis, e.coe_toBasis_repr_apply, e.repr_apply_apply]
  have diagonal (B : Module.End ℝ X) (u : ι → ℝ)
      (hu : ∀ i, B (e i) = u i • e i) :
      LinearMap.trace ℝ X B = ∑ i, u i := by
    rw [tr]
    simp only [hu, real_inner_smul_right, e.inner_eq_one, mul_one]
  have pair (B J : Module.End ℝ X) (u : ι → ℝ)
      (hu : ∀ i, B (e i) = u i • e i) :
      LinearMap.trace ℝ X (J * (B-1)) =
        ∑ i, inner ℝ (e i) (J (e i)) * (u i - 1) := by
    rw [tr]
    apply Finset.sum_congr rfl
    intro i _
    rw [Module.End.mul_apply, LinearMap.sub_apply, Module.End.one_apply, hu i,
      map_sub, map_smul, inner_sub_right, real_inner_smul_right]
    ring
  let d (i : ι) := inner ℝ (e i) (L (e i))
  have hd (i : ι) : b ≤ d i := by
    have h := hl (e i)
    rw [e.norm_eq_one, one_pow, mul_one, real_inner_comm] at h
    exact h
  have shift (i : ι) :
      inner ℝ (e i) ((L + c • (1 : Module.End ℝ X)) (e i)) = d i + c := by
    rw [LinearMap.add_apply, LinearMap.smul_apply, Module.End.one_apply,
      inner_add_right, real_inner_smul_right, e.inner_eq_one, mul_one]
  refine ⟨diagonal N (fun i => (w i)⁻¹) hnw, diagonal A w ha, d, hd, fun _ => rfl, ?_⟩
  rw [pair N L (fun i => (w i)⁻¹) hnw, pair A _ w ha, Finset.sum_add_distrib]
  apply congrArg₂ (· + ·)
  · rfl
  · apply Finset.sum_congr rfl
    intro i _
    rw [shift]

/-- Only A needs a prescribed eigenbasis. The diagonal of L in this frame
is controlled by its quadratic form without any commutation assumption. -/
theorem rayleigh [FiniteDimensional ℝ X] {A N L : Module.End ℝ X} {b c : ℝ}
    {ι : Type*} [Fintype ι]
    (e : OrthonormalBasis ι ℝ X) (w : ι → ℝ)
    (ha : ∀ i, A (e i) = w i • e i) (hn : N * A = 1)
    (hw : ∀ i, 0 < w i) (hprod : (∏ i, w i) = 1)
    (hl : ∀ x, b * ‖x‖^2 ≤ inner ℝ (L x) x) (hb : 0 ≤ b) (hc : 0 ≤ b+c) :
    0 ≤ b * (LinearMap.trace ℝ X N - Module.finrank ℝ X) ∧
    0 ≤ (b+c) * (LinearMap.trace ℝ X A - Module.finrank ℝ X) ∧
    b * (LinearMap.trace ℝ X N - Module.finrank ℝ X) +
      (b+c) * (LinearMap.trace ℝ X A - Module.finrank ℝ X) ≤
      LinearMap.trace ℝ X (L * (N-1)) +
      LinearMap.trace ℝ X ((L + c • (1 : Module.End ℝ X)) * (A-1)) := by
  obtain ⟨hN, hA, d, hd, _, he⟩ := rayleigh_data e w ha hn hw hl c
  rw [hN, hA, he, Module.finrank_eq_card_basis e.toBasis]
  simpa only [Finset.card_univ] using Crossing.spectral_comparison Finset.univ w d b c
    (fun i _ => hw i) hprod (fun i _ => hd i) hb hc

/-- Subtract b from each Rayleigh quotient to obtain a nonnegative residual.
The product constraint is kept for the quantitative estimates downstream. -/
theorem rayleigh_loss [FiniteDimensional ℝ X] {A N L : Module.End ℝ X} {b : ℝ}
    {ι : Type*} [Fintype ι]
    (e : OrthonormalBasis ι ℝ X) (w : ι → ℝ)
    (ha : ∀ i, A (e i) = w i • e i) (hn : N * A = 1)
    (hw : ∀ i, 0 < w i) (_hprod : (∏ i, w i) = 1)
    (hl : ∀ x, b * ‖x‖^2 ≤ inner ℝ (L x) x) (c : ℝ) :
    ∃ d : ι → ℝ, (∀ i, 0 ≤ d i) ∧ (∀ i, d i = inner ℝ (e i) (L (e i)) - b) ∧
      LinearMap.trace ℝ X (L * (N-1)) +
        LinearMap.trace ℝ X ((L + c • (1 : Module.End ℝ X)) * (A-1)) =
        LiMath.Geometry.Transport27.dissipation d w b (b+c) := by
  obtain ⟨_, _, d, hd, hd', he⟩ := rayleigh_data e w ha hn hw hl c
  refine ⟨fun i => d i - b, fun i => sub_nonneg.mpr (hd i), fun i => congrArg (fun z => z - b) (hd' i), ?_⟩
  rw [he, LiMath.Geometry.Transport27.dissipation]
  apply Finset.sum_congr rfl
  intro i _
  ring

end Crossing.MetricOT
