import Frontier.FluxRecession
import Frontier.CollarWeighted

/-! A derivative bound with a constant term suffices for passage. -/
open Set Filter Metric MeasureTheory LiMath.Analysis
open scoped Topology ContDiff NNReal ENNReal
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian Crossing.Alex Crossing.MetricOT
variable {n : ℕ} {K E : Set (Model.X n)} {u p : Model.X n → Model.X n}
  {φ Φ ψ β J τ σ g : Model.X n → ℝ} {H U : Model.X n → Model.X n →L[ℝ] Model.X n}
  {L R L₀ : ℝ≥0} {A B C a δ c : ℝ} {x y z t : Model.X n}

variable {S : Model.X n → Model.X n} {M : ℝ}

def originalCollarFlux (g : Model.X n → ℝ) (S : Model.X n → Model.X n)
    (w : Model.X n × Model.X n) :=
  g (w.2 - collarInverseValue w.1 (S w.1)) • collarField w.1

theorem originalCollarFlux_smooth (hg : ContDiff ℝ 1 g) (hs : ContDiff ℝ 1 S) :
    ContDiff ℝ 1 (originalCollarFlux g S) := by
  have hx : ContDiff ℝ 1 (fun z => collarInverseValue z (S z)) :=
    (reciprocalW_C1 n).smul hs
  exact (hg.comp (contDiff_snd.sub (hx.comp contDiff_fst))).smul
    ((collarField_C1 n).comp contDiff_fst)

theorem originalCollarFlux_trace (hg : ContDiff ℝ 1 g) (hs : ContDiff ℝ 1 S)
    (z y : Model.X n) (Q : Model.X n →L[ℝ] Model.X n) :
    fluxTrace (originalCollarFlux g S) z y Q =
      collarDensity g y z (S z) (fderiv ℝ S z) Q := by
  let q : Model.X n → Model.X n := fun x => Q (x-y)+z
  have hq : ContDiff ℝ 1 q :=
    (Q.contDiff.comp (contDiff_id.sub contDiff_const)).add contDiff_const
  have hy : q y = z := by simp [q]
  have hd : fderiv ℝ q y = Q := by
    have h := (Q.hasFDerivAt.comp y ((hasFDerivAt_id (𝕜 := ℝ) y).sub_const y)).add_const z
    simpa only [q, Function.comp_def, id_eq, ContinuousLinearMap.comp_id] using h.fderiv
  have h := (fluxTrace_smooth (originalCollarFlux_smooth hg hs) hq y).trans
    (collarDensity_eq hg hs hq y)
  rwa [hy,hd] at h

theorem originalCollarFlux_test (hg : ContDiff ℝ 1 g) (hs : ContDiff ℝ 1 S)
    (h₀ : ∀ y, ‖g y‖ ≤ 1) (h₁ : ∀ y, ‖fderiv ℝ g y‖ ≤ 2)
    (hL : LipschitzWith L S) (hm : 0 ≤ M) (hM : ∀ z, ‖S z‖ ≤ M * W z) :
    FluxTest (originalCollarFlux g S) (collarTestScale L M) 2 1 ∧
    ∀ z y, ‖originalCollarFlux g S (z,y)‖ ≤ collarTestScale L M * (1-‖normal z‖) := by
  have hf (z y : Model.X n) : ‖originalCollarFlux g S (z,y)‖ ≤ reciprocalW z ^ 2 := by
    unfold originalCollarFlux
    rw [norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (h₀ _)).trans (collarField_bound _).1
  constructor
  · refine FluxTest.of_affine_estimate (originalCollarFlux_smooth hg hs) ?_ ?_
    · rintro ⟨z,y⟩
      exact (hf z y).trans (pow_le_one₀ (reciprocalW_pos z).le (reciprocalW_le_one z))
    intro z y Q hsym hp
    rw [originalCollarFlux_trace hg hs]
    have hD : ‖fderiv ℝ S z‖ ≤ (L:ℝ) := norm_fderiv_le_of_lipschitz ℝ hL
    exact collarDensity_bound hsym hp hD hm (hM z) h₀ h₁
  intro z y
  have he : 2 ≤ collarTestScale L M := by
    unfold collarTestScale
    linarith only [hm,L.coe_nonneg]
  exact (hf z y).trans ((collarField_bound z).2.trans
    (mul_le_mul_of_nonneg_right he (sub_nonneg.mpr (norm_normal_lt_one _).le)))

end Crossing.Contact
end
