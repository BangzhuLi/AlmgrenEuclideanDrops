import Frontier.OriginalCollarError
import Frontier.OriginalCollarPassage

/-! Weighted tests of the actual transport using smoothings of W times its inverse slope. -/
open Set Filter Metric MeasureTheory LiMath.Analysis
open scoped Topology ContDiff NNReal ENNReal
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian Crossing.Alex Crossing.MetricOT
variable {n : ℕ} {K E : Set (Model.X n)} {u p : Model.X n → Model.X n}
  {φ Φ ψ β J τ σ g : Model.X n → ℝ} {H U : Model.X n → Model.X n →L[ℝ] Model.X n}
  {L R L₀ : ℝ≥0} {A B C a δ c : ℝ} {x y z t : Model.X n}

variable {S : Model.X n → Model.X n} {M r : ℝ}

def OriginalSmoothing (S : Model.X n → Model.X n) (L : ℝ≥0) (M : ℝ) : Prop :=
  ∃ V : ℕ → Model.X n → Model.X n,
    (∀ j, ContDiff ℝ 1 (V j)) ∧ (∀ j, LipschitzWith L (V j)) ∧
    (∀ j z, ‖V j z‖ ≤ M * W z) ∧
    (∀ᵐ z ∂volume, Tendsto (fun j => V j z) atTop (𝓝 (S z)) ∧
      Tendsto (fun j => fderiv ℝ (V j) z) atTop (𝓝 (fderiv ℝ S z)))

def originalTestFactor (L : ℝ≥0) (M C c : ℝ) :=
  collarTestScale L M + collarErrorScale C (W (1/(2*c))) (W (1/(2*c))) *
    (1 + Real.sqrt 1)

theorem original_weighted_of_smoothing
    (hn : 1 ≤ n) (hk : Model.body K)
    (hu : Supports (envelope K) u K) (hl : LipschitzOnWith L₀ u K)
    (hc : 0 < c)
    (hch : ∀ p w, Outer K p w → ∀ y ∈ K, c * ‖y-p‖^2 ≤ inner ℝ w (p-y))
    (ht : ZeroScalePair K E (slope (envelope K) u 0) φ H U)
    (hd : TransportDefect K E (slope (envelope K) u 0) φ (dualValue φ) H U
      (fun x => (radius (envelope K) u x)⁻¹) J)
    (htrace : ∀ᵐ x ∂volume.restrict K, inverseCost (slope (envelope K) u 0 x)
      (fderiv ℝ (slope (envelope K) u 0) x) ≤ C)
    (hS : LipschitzWith L S)
    (hT : ∀ x ∈ interior K, S (slope (envelope K) u 0 x) =
      W (slope (envelope K) u 0 x) • x)
    (he : Model.finitePerimeter E) (hv : volume E ≠ ⊤)
    (hM : 0 ≤ M) (hsm : OriginalSmoothing S L M) (hC : 0 ≤ C)
    (hdef : inverseLoss E (dualValue φ) U + (∫ x in K, J x) = δ) :
    let p := slope (envelope K) u 0
    WeightedDisplacementTest K (gradient φ ∘ p) (traceDiv (collarField ∘ p)) δ
      (originalTestFactor L M C c) := by
  intro p
  obtain ⟨V,hs,hL,hv',hj⟩ := hsm
  let Y := gradient φ ∘ p
  obtain ⟨_,hp,ha,_⟩ := interior_slope_geometry hn hk hu hl
  have hy : AEMeasurable Y (volume.restrict K) := (gradient_measurable φ).comp_aemeasurable hp
  have hmap : (volume.restrict K).map Y = volume.restrict E := ht.push
  have h₀ : 0 ≤ (∫ x in K, J x) := integral_nonneg_of_ae hd.nonneg
  have hδ : 0 ≤ δ := hdef ▸ add_nonneg hd.inverse_nonneg h₀
  have hcost : (∫ x in K, J x) ≤ 1 * δ := by linarith only [hdef,hd.inverse_nonneg]
  have hpass : 0 ≤ collarTestScale L M := by unfold collarTestScale; positivity
  have herr : 0 ≤ collarErrorScale C (W (1/(2*c))) (W (1/(2*c))) := by
    have hw := W_pos (1/(2*c))
    unfold collarErrorScale
    positivity
  refine weighted_test_of_compensated hk.1.measure_ne_top hy hδ hpass herr zero_le_one
    hd.integrable hd.nonneg hcost (collar_trace_measurable p).aestronglyMeasurable ?_
  intro f hf hfr hfg
  have hf' : ContDiff ℝ 1 f := hf.of_le (by simp)
  have h₁ (y) : ‖f y‖ ≤ 1 := (Real.norm_of_nonneg (hfr y).1).le.trans (hfr y).2
  have h₂ (y) : ‖fderiv ℝ f y‖ ≤ 2 * Real.sqrt (f y) := by
    have h : ‖gradient f y‖ = ‖fderiv ℝ f y‖ :=
      (InnerProductSpace.toDual ℝ (Model.X n)).symm.norm_map _
    exact h.ge.trans (hfg y)
  have h₃ (y) : ‖fderiv ℝ f y‖ ≤ 2 :=
    (h₂ y).trans (mul_le_of_le_one_right (by norm_num)
      (by simpa using Real.sqrt_le_sqrt (hfr y).2))
  let F := originalCollarDensity f S (dualValue φ) U
  obtain ⟨hfi,hfl⟩ := ht.collar_passage hn he hv ha hf' h₁ h₃ hs hL hM hv' hj
  have hfi' : Integrable F ((volume.restrict K).map Y) := by rw [hmap];exact hfi
  refine ⟨F ∘ Y,hfi'.comp_aemeasurable hy,?_,
    original_collar_error hn hk hu hl hc hch ht hd htrace hS hT hfr h₂⟩
  have heq : (∫ x in K, (F ∘ Y) x) = ∫ y in E, F y := by
    simpa only [Function.comp_def,hmap] using (integral_map hy hfi'.aestronglyMeasurable).symm
  rw [heq]
  exact hfl.trans (mul_le_mul_of_nonneg_left (by linarith only [hdef,h₀]) hpass)

end Crossing.Contact
end
