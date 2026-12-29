module

public import Frontier.CollarThin

@[expose] public section

/-! Divergence bounds on a compact reference core complement. We can
choose the core using the limiting body before constructing the sequences. -/
open Set Filter Metric MeasureTheory LiMath.Analysis
open scoped Topology NNReal ENNReal
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian Crossing.Alex
variable {n : ℕ} {K E : Set (Model.X n)} {u p T S V q : Model.X n → Model.X n}
  {φ Φ ψ β J g : Model.X n → ℝ} {H U : Model.X n → Model.X n →L[ℝ] Model.X n}
  {B R L : ℝ≥0} {C M r b a δ c : ℝ} {x y z e : Model.X n}
  {D Q : Model.X n →L[ℝ] Model.X n}


def collarWidth (c a C : ℝ) : ℝ :=
  (a/2)^2 / ((1 + 2/c)*(2 + W (1/(2*c))*C))

theorem collarWidth_pos (ha : 0 < a) (hc : 0 < c) (hC : 0 ≤ C) :
    0 < collarWidth c a C := by
  have hw := W_pos (1/(2*c))
  unfold collarWidth
  positivity

theorem collar_core_compact (hn : 1 ≤ n) (hk : Model.body K) {τ : ℝ} (ht : 0 < τ) :
    IsCompact {x | signedSupport K x ≤ -τ} ∧
      {x | signedSupport K x ≤ -τ} ⊆ interior K := by
  refine ⟨signed_sublevel_compact hn hk _,?_⟩
  intro x hx
  have hm : signedSupport K x < 0 := lt_of_le_of_lt hx (neg_neg_of_pos ht)
  have hv := (signedSupport_nonpos_iff hn hk).mp hm.le
  by_contra he
  exact hm.ne (signedSupport_frontier hn hk ⟨subset_closure hv,he⟩)

theorem collar_thin_core {F : Set (Model.X n)} {τ : ℝ}
    (hn : 1 ≤ n) (hf : Model.body F) (hk : Model.body K)
    (hc : 0 < c)
    (hch : ∀ p w, Outer K p w → ∀ y ∈ K, c * ‖y-p‖^2 ≤ inner ℝ w (p-y))
    (hhi : K ⊆ {y | signedSupport F y ≤ τ})
    (hC : 0 ≤ C) (ht : τ ≤ collarWidth c a C) (hδ : δ^2 ≤ τ)
    (hx : x ∈ K) (hτ : x ∉ {y | signedSupport F y ≤ -τ}) :
    height (envelope K) δ x ^ 2 * (2 + W (1/(2*c))*C) ≤ (a/2)^2 := by
  have hw := W_pos (1/(2*c))
  have hh := collar_height_outer hn hf hk hc hch hhi hx (not_le.mp hτ).le δ
  apply le_trans (mul_le_mul_of_nonneg_right
    (hh.trans (add_le_add_left hδ _)) (by positivity))
  unfold collarWidth at ht
  convert (le_div_iff₀ (by positivity)).mp ht using 1
  ring

end Crossing.Contact
end
