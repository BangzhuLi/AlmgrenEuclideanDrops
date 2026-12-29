module

public import Frontier.Loss

@[expose] public section

noncomputable section
namespace Crossing.MetricOT
open LiMath.Geometry.StressMetric
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] {A N : Module.End ℝ X}

omit [FiniteDimensional ℝ X] in
/-- The inverse has the reciprocal spectrum in the very same frame. -/
theorem paired_positive {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ X)
    (w : ι → ℝ) (he : ∀ i, A (e i) = w i • e i) (hw : ∀ i, 0 < w i)
    (hn : N * A = 1) :
    (∀ i, N (e i) = (w i)⁻¹ • e i) ∧
    (∀ x, x ≠ 0 → 0 < inner ℝ (A x) x) ∧ (∀ x, x ≠ 0 → 0 < inner ℝ (N x) x) := by
  have hi (i : ι) : N (e i) = (w i)⁻¹ • e i := by
    have h := LinearMap.congr_fun hn (e i)
    rw [Module.End.mul_apply, he, map_smul, Module.End.one_apply] at h
    exact (inv_smul_smul₀ (hw i).ne' (N (e i))).symm.trans (congrArg (fun z => (w i)⁻¹ • z) h)
  have pos (B : Module.End ℝ X) (u : ι → ℝ) (hb : ∀ i, B (e i) = u i • e i)
      (hu : ∀ i, 0 < u i) (x : X) (hx : x ≠ 0) : 0 < inner ℝ (B x) x := by
    have hform : inner ℝ (B x) x = ∑ i, u i * (inner ℝ (e i) x * inner ℝ (e i) x) := by
      calc
        _ = inner ℝ (B (∑ i, inner ℝ (e i) x • e i)) x := by rw [e.sum_repr']
        _ = _ := by
          simp only [map_sum, map_smul, hb, sum_inner, real_inner_smul_left]
          exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _
    have hne : ∃ i, inner ℝ (e i) x ≠ 0 := by
      by_contra! h
      apply hx
      rw [← e.sum_repr' x]
      simp [h]
    obtain ⟨i, h⟩ := hne
    rw [hform]
    exact Finset.sum_pos' (fun j _ => mul_nonneg (hu j).le (mul_self_nonneg _))
      ⟨i, Finset.mem_univ i, mul_pos (hu i) (mul_self_pos.mpr h)⟩
  exact ⟨hi, pos A w he hw, pos N _ hi (fun i => inv_pos.mpr (hw i))⟩

/-- The spectral certificate and the trace comparison are for the same
operators. All parameters in this proposition are outputs except G,H,U. -/
def SpectralPair (G H U : Module.End ℝ X) : Prop :=
  let M := H * G
  ∃ (S R N : Module.End ℝ X)
    (e : OrthonormalBasis (Fin (Module.finrank ℝ X)) ℝ X)
    (w : Fin (Module.finrank ℝ X) → ℝ),
    S.IsSymmetric ∧ (∀ x, x ≠ 0 → 0 < inner ℝ (S x) x) ∧ S * S = G ∧
    S * R = 1 ∧ R * S = 1 ∧ R.IsSymmetric ∧
    N * M = 1 ∧ M * N = 1 ∧ G * N = U ∧ LinearMap.det N = 1 ∧
    S * M * R = S * H * S ∧ S * N * R = R * U * R ∧
    (S * M * R).IsSymmetric ∧ (S * N * R).IsSymmetric ∧
    (∀ x, x ≠ 0 → 0 < inner ℝ ((S * M * R) x) x) ∧
    (∀ x, x ≠ 0 → 0 < inner ℝ ((S * N * R) x) x) ∧
    (∀ i, (S * M * R) (e i) = w i • e i) ∧
    (∀ i, (S * N * R) (e i) = (w i)⁻¹ • e i) ∧
    (∀ i, 0 < w i) ∧ (∏ i, w i) = 1 ∧
    ∀ (L : Module.End ℝ X) (b c : ℝ), Lower G L b → 0 < b → 0 ≤ b+c →
      (∀ v, b * ‖v‖ ^ 2 ≤ inner ℝ ((S * L * R) v) v) ∧
      (∀ v, 0 ≤ inner ℝ ((S * (L + c • (1 : Module.End ℝ X)) * R) v) v) ∧
      TraceBounds M N L b c ∧ Remainder w (fun i => inner ℝ (e i) ((S * L * R) (e i))) b c (loss M N L c)

end Crossing.MetricOT

