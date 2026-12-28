import Frontier.SelectedGeometry
import Frontier.OriginalLimitLayer

/-! Constants for the choice of smooth approximation precede the target.
The geometric inputs and the original transport estimates are both
obtained from the selected sequence. -/
open Set Filter Metric MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K : Set (Model.X n)} {g : Model.X n → ℝ} {v R : ℝ}
  {S : ℕ → Set (Model.X n)} {f : ℕ → Model.X n → ℝ} {χ : ℕ → ℕ}

theorem SelectedBodies.layer_geometry (h : SelectedBodies g v f S χ K R)
    (hn : 2 ≤ n) (hv : 0 < v) (hg : Model.potential g) :
    ∃ c M r : ℝ, 0 < c ∧ 0 < r ∧ r ≤ 1 ∧
      OriginalFamily K v c M r R (S ∘ χ) (f ∘ χ)
        (fun j => surfacePressure (S (χ j)) (f (χ j)))
        (fun j => hausdorffDist (S (χ j)) K) := by
  obtain ⟨c,M,r,hc,hr,hr',_,hK,hN,hvK,he,hstat,hs,hconv,hb,hch,hlo,hup,hm,hi,hroll,houter⟩ :=
    h.original_geometry hn hv hg
  exact ⟨c,M,r,hc,hr,hr',hK,hN,hvK,he,hstat,hs,hconv,hb,hch,hlo,hup,hm,hi,hroll,houter⟩

theorem SelectedBodies.limit_layer (h : SelectedBodies g v f S χ K R)
    (hn : 2 ≤ n) (hv : 0 < v) (hg : Model.potential g) :
    HasLimitLayer g K v := by
  obtain ⟨c,M,r,hc,hr,hr',ha⟩ := h.layer_geometry hn hv hg
  exact h.layer_of_original_family hn hg hv hr hr' hc ha

end Crossing.Contact
end
