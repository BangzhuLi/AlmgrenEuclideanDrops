import Frontier.StationaryPair
import Frontier.LayerBudgetNorm

/-! The boundary-layer test has a nonzero Borel weight τ².
The affine pullback computes the paired divergence at every jet. -/
open Set Filter Metric MeasureTheory LiMath.Analysis
open scoped Topology ContDiff NNReal ENNReal
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian Crossing.Alex Crossing.MetricOT
variable {n : ℕ} {K E : Set (Model.X n)} {u p : Model.X n → Model.X n}
  {φ Φ ψ β J τ σ g : Model.X n → ℝ} {H U : Model.X n → Model.X n →L[ℝ] Model.X n}
  {L R L₀ : ℝ≥0} {A B C a δ c : ℝ} {x y z t : Model.X n}

variable {s : Model.X n → ℝ}

def originalLayerFlux (τ s : Model.X n → ℝ) (z : Model.X n × Model.X n) :=
  (τ z.2 - s z.1)^2 • normal z.1

theorem originalLayerFlux_smooth (ht : ContDiff ℝ 1 τ) (hs : ContDiff ℝ 1 s) :
    ContDiff ℝ 1 (originalLayerFlux τ s) :=
  (((ht.comp contDiff_snd).sub (hs.comp contDiff_fst)).pow 2).smul
    (normal_C1.comp contDiff_fst)

theorem originalLayerFlux_trace (ht : ContDiff ℝ 1 τ) (hs : ContDiff ℝ 1 s)
    (z y : Model.X n) (Q : Model.X n →L[ℝ] Model.X n) :
    fluxTrace (originalLayerFlux τ s) z y Q =
      layerFluxDensity τ y z (s z) (fderiv ℝ s z) Q := by
  let q : Model.X n → Model.X n := fun x => Q (x-y)+z
  have hq : ContDiff ℝ 1 q :=
    (Q.contDiff.comp (contDiff_id.sub contDiff_const)).add contDiff_const
  have hy : q y = z := by simp [q]
  have hd : fderiv ℝ q y = Q := by
    have h := (Q.hasFDerivAt.comp y ((hasFDerivAt_id (𝕜 := ℝ) y).sub_const y)).add_const z
    simpa only [q, Function.comp_def, id_eq, ContinuousLinearMap.comp_id] using h.fderiv
  have e := layerFluxDensity_eq ht hs hq 0 y
  have he : (fun x => ((0:ℝ)-(τ x-s (q x))^2) • normal (q x)) =
      -(fun x => originalLayerFlux τ s (q x,x)) := by
    funext x
    simp only [zero_sub,neg_smul,Pi.neg_apply,originalLayerFlux]
  rw [he,traceDiv,fderiv_neg,ContinuousLinearMap.toLinearMap_neg,map_neg,zero_mul,
    zero_sub,neg_inj] at e
  have h := (fluxTrace_smooth (originalLayerFlux_smooth ht hs) hq y).trans e
  rwa [hy,hd] at h

theorem originalLayerFlux_boundary (hτ : ∀ y, |τ y| ≤ A)
    (hs : ∀ z, |s z| ≤ A * (1-‖normal z‖^2))
    (z y ν : Model.X n) (hν : ‖ν‖ = 1) :
    (τ y)^2 - inner ℝ ν (originalLayerFlux τ s (z,y)) ≤
      8*A^2 * (1-inner ℝ ν (normal z)) := by
  obtain ⟨h₁,h₂⟩ := layer_budget_gap
    ⟨norm_nonneg _,(norm_normal_lt_one z).le⟩ (hτ y) (hs z) le_rfl
  have h₃ := real_inner_le_norm ν (normal z)
  rw [hν,one_mul] at h₃
  have h₄ := mul_le_mul_of_nonneg_left h₃ (sub_nonneg.mpr h₁)
  simp only [originalLayerFlux,real_inner_smul_right]
  linarith only [h₂,h₄]

end Crossing.Contact
end
