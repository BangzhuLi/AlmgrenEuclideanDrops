import Frontier.OriginalSlopeMetric
import Frontier.OriginalTraceBound

/-! Boundary-strip coercivity for the unregularized slope. -/
open Set Filter Metric MeasureTheory LiMath.Analysis
open scoped Topology NNReal ENNReal
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian
variable {n : ℕ} {K : Set (Model.X n)} {u : Model.X n → Model.X n}
    {B : ℝ≥0} {C a c : ℝ} {x : Model.X n}

theorem original_collar_divergence {F : Set (Model.X n)} {τ : ℝ}
    (hn : 1 ≤ n) (hf : Model.body F) (hk : Model.body K)
    (hu : Supports (envelope K) u K) (hl : LipschitzOnWith B u K)
    (hc : 0 < c)
    (hch : ∀ p w, Outer K p w → ∀ y ∈ K, c * ‖y-p‖^2 ≤ inner ℝ w (p-y))
    (htrace : ∀ᵐ y ∂volume.restrict K, inverseCost (slope (envelope K) u 0 y)
      (fderiv ℝ (slope (envelope K) u 0) y) ≤ C)
    (ha : 0 < a) (hi : closedBall x a ⊆ K) (hC : 0 ≤ C)
    (hhi : K ⊆ {y | signedSupport F y ≤ τ}) (hτ : τ ≤ collarWidth c a C) (hτ₀ : 0 < τ) :
    let p := slope (envelope K) u 0
    let d := traceDiv (collarField ∘ p)
    (∀ᵐ y ∂volume.restrict K, |d y| ≤ 4*C) ∧
      (∀ᵐ y ∂volume.restrict K, y ∉ {v | signedSupport F v ≤ -τ} → (W (1/(2*c)))⁻¹ ≤ d y) := by
  intro p d
  let v := EuclideanSpace.basisFun (Fin n) ℝ ⟨0,hn⟩
  let w := x + a • v
  have hdist : dist x w = a := by
    rw [dist_comm,dist_eq_norm,show w - x = a • v by unfold w; abel,norm_smul,
      Real.norm_of_nonneg ha.le,show ‖v‖ = 1 from
        (EuclideanSpace.basisFun (Fin n) ℝ).norm_eq_one _,mul_one]
  have hx := hi (mem_closedBall_self ha.le)
  have hw : w ∈ K := hi (by rw [mem_closedBall,dist_comm,hdist])
  have hi' : ∀ᵐ y ∂volume.restrict K, y ∈ interior K := by
    rw [← interior_body_volume_eq hk]
    exact ae_restrict_mem isOpen_interior.measurableSet
  have hs := (interior_height_data hn hk hu hl).1
  have hg := (interior_slope_geometry hn hk hu hl).2.2.2.2
  suffices h : ∀ᵐ y ∂volume.restrict K,
      |d y| ≤ 4*C ∧ (y ∉ {v | signedSupport F v ≤ -τ} → (W (1/(2*c)))⁻¹ ≤ d y) from
    ⟨h.mono fun _ he => he.1,h.mono fun _ he => he.2⟩
  filter_upwards [hi',hg,htrace,hl.ae_differentiableWithinAt (μ := volume) hk.1.measurableSet]
    with y hy hy₀ ht hd
  have hdu := hd.differentiableAt (mem_interior_iff_mem_nhds.mp hy)
  change DifferentiableAt ℝ p y ∧ _ at hy₀
  have hpos (v) : 0 ≤ inner ℝ (fderiv ℝ p y v) v := by
    by_cases h : v = 0
    · simp [h]
    exact (hy₀.2.1 v h).le
  change inverseCost (p y) (fderiv ℝ p y) ≤ C at ht
  unfold d
  rw [collarTrace_eq hy₀.1]
  refine ⟨(collarTrace_bound hy₀.2.2.1 hpos (p y)).trans
    (mul_le_mul_of_nonneg_left ht (by norm_num)),?_⟩
  intro hnear
  have hthin := collar_thin_core hn hf hk hc hch hhi hC hτ
    (by simpa using hτ₀.le : (0:ℝ)^2 ≤ τ) (interior_subset hy) hnear
  have he := (interior_radius_normal hn hk hu hl hy).2.1
  have hR := chord_bound (envelope_le hk.1) (hu _ (interior_subset hy)) (interior_subset hy) hx hw
  rw [hdist] at hR
  let : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have hu' : radius (envelope K) u y ≤ 1/(2*c) :=
    envelope_radius_le hk.1 hk.2.1 hy (hu _ (interior_subset hy)) hc hch
  have hw' : 1/(2*c) ≤ W (1/(2*c)) :=
    by
      apply le_of_sq_le_sq _ (W_pos _).le
      rw [W_sq,Real.norm_eq_abs,sq_abs]
      linarith only
  exact collarTrace_positive (hs y hy) (he.le.trans (hu'.trans hw'))
    (original_slope_pos hn hk hu hl hy hdu (p y)) ht hC ha (hR.trans he.ge) hthin

end Crossing.Contact
end
