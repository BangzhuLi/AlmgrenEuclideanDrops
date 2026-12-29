module

public import Frontier.BregmanAE
public import Frontier.DoubleTransport

@[expose] public section

/-! Interior slopes via quantiles. -/
open Set Filter MeasureTheory Metric
open MeasureTheory.Measure
open scoped Topology ContDiff NNReal ENNReal Pointwise
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K : Set (Model.X n)} {p u x : Model.X n} {r t b : ℝ}
variable {g : Model.X n → ℝ} {v a : ℝ}

variable {E A C D : Set (Model.X n)} {q : Model.X n} {ε R ρ : ℝ}

/-- Uniform local subgradient bound from directional mass and one quantile
of the inverse slope distribution. No first moment of the slopes is used. -/
theorem subgradient_bound_of_directional_mass {y w : Model.X n} {σ η T M : ℝ}
    (hσ : 0 < σ) (hT : 0 < T) (hM : 0 ≤ M)
    (hm : ∀ u : Model.X n, ‖u‖ = 1 →
      ∃ F : Set (Model.X n), MeasurableSet F ∧ F ⊆ E ∩ closedBall 0 T ∧
        ENNReal.ofReal η < volume F ∧ ∀ z ∈ F, σ < inner ℝ u (z - y))
    (he : E ∩ closedBall 0 T ⊆ A)
    (hg : ConvexOn ℝ univ g) {L : ℝ≥0} (hl : LipschitzWith L g)
    (hq : (volume.restrict A) {z | M < ‖gradient g z‖} ≤ ENNReal.ofReal η)
    (hx : x ∈ ball y (σ/2))
    (hw : ∀ z, g x + inner ℝ w (z-x) ≤ g z) :
    ‖w‖ ≤ M * (T + ‖y‖ + σ/2) / (σ/2) := by
  have hhalf := half_pos hσ
  by_cases hw0 : w = 0
  · rw [hw0,norm_zero]
    positivity
  let u := ‖w‖⁻¹ • w
  have hu : ‖u‖ = 1 := by simpa [u] using (norm_smul_inv_norm (𝕜 := ℝ) hw0)
  obtain ⟨F,hF,hsub,hη,hdir⟩ := hm u hu
  have hex : ∃ z ∈ F, DifferentiableAt ℝ g z ∧ ‖gradient g z‖ ≤ M := by
    by_contra! h
    have hd : ∀ᵐ z ∂volume, DifferentiableAt ℝ g z := hl.ae_differentiableAt
    have hlower : (volume.restrict A) F ≤ (volume.restrict A) {z | M < ‖gradient g z‖} := by
      apply measure_mono_ae
      filter_upwards [ae_restrict_of_ae (s := A) hd] with z hz
      exact fun hmem => h z hmem hz
    rw [Measure.restrict_apply hF,Set.inter_eq_left.mpr (hsub.trans he)] at hlower
    exact hη.not_ge (hlower.trans hq)
  obtain ⟨z,hz,hd,hzM⟩ := hex
  have hx' : ‖x-y‖ < σ/2 := by simpa [mem_ball,dist_eq_norm] using hx
  have hzT : ‖z‖ ≤ T := by simpa [mem_closedBall] using (hsub hz).2
  have hux : inner ℝ u (x-y) < σ/2 := by
    refine (le_abs_self _).trans_lt ?_
    rw [← Real.norm_eq_abs]
    refine (norm_inner_le_norm u (x-y)).trans_lt ?_
    rwa [hu,one_mul]
  have hul : σ/2 ≤ inner ℝ u (z-x) := by
    have heq : z-x = (z-y) - (x-y) := by abel
    rw [heq,inner_sub_right]
    linarith only [hdir z hz,hux]
  have hnorm : ‖z-x‖ ≤ T + ‖y‖ + σ/2 := by
    rw [show z-x = (z-y) - (x-y) by abel]
    exact (norm_sub_le _ _).trans (add_le_add
      ((norm_sub_le _ _).trans (add_le_add hzT le_rfl)) hx'.le)
  have hs : g z + inner ℝ (gradient g z) (x-z) ≤ g x :=
    OAI.WeakMTWTransport.ConvexProximal.gradient_subgradient hg hd.hasFDerivAt x (mem_univ _)
  rw [← neg_sub z x, inner_neg_right] at hs
  apply (le_div_iff₀ hhalf).mpr
  calc
    ‖w‖ * (σ/2) ≤ ‖w‖ * inner ℝ u (z-x) := mul_le_mul_of_nonneg_left hul (norm_nonneg _)
    _ = inner ℝ w (z-x) := by
      rw [← real_inner_smul_left,show ‖w‖ • u = w from smul_inv_smul₀ (norm_ne_zero_iff.mpr hw0) _]
    _ ≤ inner ℝ (gradient g z) (z-x) := by linarith only [hs,hw z]
    _ ≤ ‖gradient g z‖ * ‖z-x‖ := by
      apply (le_abs_self _).trans
      rw [← Real.norm_eq_abs]
      exact norm_inner_le_norm _ _
    _ ≤ M * (T + ‖y‖ + σ/2) := mul_le_mul hzM hnorm (norm_nonneg _) hM

/-- The restriction on the source is pushed exactly, without requiring
a normalization, a first moment bound, or global smoothness. -/
theorem inverse_tail_transfer {f : Model.X n → Model.X n} {η M : ℝ}
    (hf : AEMeasurable f (volume.restrict K))
    (hm : (volume.restrict A).map (gradient g) = (volume.restrict K).map f)
    (h : (volume.restrict K) {x | M < ‖f x‖} ≤ ENNReal.ofReal η) :
    (volume.restrict A) {z | M < ‖gradient g z‖} ≤ ENNReal.ofReal η := by
  let B : Set (Model.X n) := {z | M < ‖z‖}
  have hB : MeasurableSet B := measurableSet_lt measurable_const measurable_norm
  change (volume.restrict A) (gradient g ⁻¹' B) ≤ _
  rw [← Measure.map_apply (Crossing.Alex.gradient_measurable g) hB,hm,
    Measure.map_apply_of_aemeasurable hf hB]
  exact h


end Crossing.Contact
end
