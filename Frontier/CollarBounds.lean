module

public import Frontier.CollarCore

@[expose] public section

/-! The reference core can be chosen on the fixed limiting body. -/
open Set Filter Metric MeasureTheory LiMath.Analysis
open scoped Topology NNReal ENNReal
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian Crossing.Alex
variable {n : ℕ} {K E : Set (Model.X n)} {u p T S V q : Model.X n → Model.X n}
  {φ Φ ψ β J g : Model.X n → ℝ} {H U : Model.X n → Model.X n →L[ℝ] Model.X n}
  {B R L : ℝ≥0} {C M r b a δ c : ℝ} {x y z e : Model.X n}
  {D Q : Model.X n →L[ℝ] Model.X n}


theorem collar_divergence_bounds {F : Set (Model.X n)} {τ : ℝ}
    (hn : 1 ≤ n) (hf : Model.body F) (hk : Model.body K)
    (hu : Supports (envelope K) u K) (hl : LipschitzOnWith B u K)
    (hc : 0 < c)
    (hch : ∀ p w, Outer K p w → ∀ y ∈ K, c * ‖y-p‖^2 ≤ inner ℝ w (p-y))
    (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (htrace : ∀ᵐ y ∂volume.restrict K, inverseCost (slope (envelope K) u δ y)
      (fderiv ℝ (slope (envelope K) u δ) y) ≤ C)
    (ha : 0 < a) (hi : closedBall x a ⊆ K) (hC : 0 ≤ C)
    (hhi : K ⊆ {y | signedSupport F y ≤ τ}) (hτ : τ ≤ collarWidth c a C) (hδ'' : δ^2 ≤ τ) :
    let p := slope (envelope K) u δ
    let d := traceDiv (collarField ∘ p)
    (∀ᵐ y ∂volume.restrict K, |d y| ≤ 4*C) ∧
      (∀ᵐ y ∂volume.restrict K, y ∉ {v | signedSupport F v ≤ -τ} → (W (1/(2*c)))⁻¹ ≤ d y) := by
  intro p d
  apply Filter.eventually_and.mp
  have hfr : ∀ᵐ y ∂(volume : Measure (Model.X n)), y ∉ frontier K := by
    rw [ae_iff]
    simpa using hk.2.1.addHaar_frontier volume
  filter_upwards [ae_restrict_mem hk.1.measurableSet,ae_restrict_of_ae hfr,
    hl.ae_differentiableWithinAt (μ := volume) hk.1.measurableSet,htrace] with y hy hnf hd ht
  have hy' : y ∈ interior K := by
    by_contra he
    exact hnf ⟨subset_closure hy,he⟩
  have hdu := hd.differentiableAt (mem_interior_iff_mem_nhds.mp hy')
  have hdp : DifferentiableAt ℝ p y := envelope_slope_differentiable hk hu hl hδ hy' hdu
  have hsg : (fderiv ℝ p y).toLinearMap.IsSymmetric :=
    symmetric_support_derivative hk.2.1 hk.2.2 (fun _ => envelope_slope_gradient hk hu hl hδ)
      hy hdp.hasFDerivAt.hasFDerivWithinAt
  have hs := envelope_height_positive hk hδ hy
  have hq (v) : ‖v‖^2 + inner ℝ (p y) v ^ 2 ≤
      height (envelope K) δ y * inner ℝ v (fderiv ℝ p y v) :=
    collar_slope_pos hk hu hl hδ hy' hdu v
  have hu' (v) : 0 ≤ inner ℝ (fderiv ℝ p y v) v := by
    rw [real_inner_comm]
    exact nonneg_of_mul_nonneg_right
      ((by positivity : 0 ≤ ‖v‖^2 + inner ℝ (p y) v ^ 2).trans (hq v)) hs
  unfold d
  rw [collarTrace_eq hdp]
  exact ⟨(collarTrace_bound hsg hu' (p y)).trans (mul_le_mul_of_nonneg_left ht (by norm_num)),
    fun he => collarTrace_positive hs (collar_scale hn hk hu hc hch hδ hδ' hy')
      (hq (p y)) ht hC ha (collar_scale_lower hn hk hu hδ ha hi hy)
      (collar_thin_core hn hf hk hc hch hhi hC hτ hδ'' hy he)⟩

end Crossing.Contact
end
