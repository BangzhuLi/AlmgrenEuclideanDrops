module

public import Frontier.LayerFluxWitness

@[expose] public section

/-! Contradiction on the same minimizing translations. A common
geometric cutoff and slope approximation on a tail suffice. -/
open Set Filter Metric MeasureTheory LiMath.Analysis
open scoped Topology ContDiff NNReal ENNReal
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian Crossing.Alex
variable {n : ℕ} {K E : Set (Model.X n)}
  {V q p : Model.X n → Model.X n} {τ s ψ φ Φ β J : Model.X n → ℝ}
  {H U : Model.X n → Model.X n →L[ℝ] Model.X n} {L R : ℝ≥0}
  {y z : Model.X n} {A B C w : ℝ} {D : Model.X n →L[ℝ] ℝ}
  {Q : Model.X n →L[ℝ] Model.X n}

variable {g : Model.X n → ℝ} {v c : ℝ} {F G : ℕ → Set (Model.X n)}
  {d η ε : ℕ → ℝ}

/-- This condition concerns only the source, its regularized chart and
a translation. In particular no test flux bound occurs in it. -/
def LayerFluxSupply (h : CalibratedFailure g v K F G d η ε) : Prop :=
  ∃ A B : ℝ, 0 < A ∧ 0 ≤ B ∧ ∀ᶠ j in atTop, ∀ t : Model.X n,
    Nonempty (LayerFluxWitness (G j) (h.chart j) t A B)

theorem CalibratedFailure.no_boundary_escape (h : CalibratedFailure g v K F G d η ε)
    (hn : 1 ≤ n) (hc : 0 < c)
    (hch : ∀ j p w, Outer (G j) p w → ∀ y ∈ G j, c * ‖y-p‖^2 ≤ inner ℝ w (p-y))
    (hs : LayerFluxSupply h) : ¬ BoundaryEscape h := by
  obtain ⟨A,B,hA,hB,hW⟩ := hs
  rintro ⟨L,k,u,hL,hk,_,hu,_,hlarge⟩
  let C := layerPairConstant A B (collarStationaryBound h.a h.M 1) (W (1/(2*c)))
  have hC : 0 ≤ C := by
    have hw := W_pos (1/(2*c))
    have ha := h.apos
    unfold C layerPairConstant collarStationaryBound
    positivity
  let M := 8*A^2 + C * (L+1)
  have hM : 0 ≤ M := by unfold M; positivity
  obtain ⟨i,⟨V,hV,hb,hi⟩,hW'⟩ := ((hlarge M).and
    (hk.tendsto_atTop.eventually hW)).exists
  obtain ⟨w⟩ := hW' (u i)
  have hb' := h.layer_flux_budget (k i) hn hc (hch (k i)) hA hB w hV hb
  have hh := mul_le_mul_of_nonneg_left (add_le_add (hu i) (le_refl (d (k i)))) hC
  apply (not_le.mpr hi)
  refine hb'.trans ((add_le_add le_rfl hh).trans ?_)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h.failure.bounds (k i)).2.le hM)
  unfold M
  exact le_of_eq (by ring)

end Crossing.Contact
end
