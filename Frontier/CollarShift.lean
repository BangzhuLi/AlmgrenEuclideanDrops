module

public import Frontier.CollarFamily
public import Frontier.AlignedTransport
public import Frontier.StationaryBalance

@[expose] public section

/-! Translate the tests and recover the paired inverse at the same shift. -/
open Set Filter Metric MeasureTheory MeasureTheory.Measure
open scoped Topology ENNReal ContDiff NNReal
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian Crossing.Alex
variable {n : ℕ} {K E V S : Set (Model.X n)}
  {p X Y : Model.X n → Model.X n} {d : Model.X n → ℝ}
  {δ b B C M : ℝ}

theorem WeightedDisplacementTest.translate
    (h : WeightedDisplacementTest K Y d δ C) (t : Model.X n) :
    WeightedDisplacementTest K (fun x => Y x + t) d δ C := by
  intro a ha hbd hgrad
  have hg (z : Model.X n) : gradient (fun w => a (w+t)) z = gradient a (z+t) := by
    unfold gradient
    rw [fderiv_comp_add_right]
  have hh := h (fun z => a (z+t)) (ha.comp (contDiff_id.add contDiff_const))
    (fun z => hbd (z+t)) (fun z => (hg z).symm ▸ hgrad (z+t))
  simpa only [show ∀ x, Y x+t-x = Y x-x+t by intro x; abel] using hh

theorem collar_core_landing {A : ℕ → Set (Model.X n)}
    {T : ℕ → Model.X n → Model.X n} {t : ℕ → Model.X n}
    (hs : IsCompact S) (hv : IsOpen V) (ho : S ⊆ V)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ᵐ x ∂volume.restrict (A j),
      x ∈ S → ‖T j x - t j - x‖ < ε) :
    ∀ᶠ j in atTop, ∀ᵐ x ∂volume.restrict (A j), x ∈ S → T j x + -t j ∈ V := by
  obtain ⟨r,hr,hsub⟩ := hs.exists_cthickening_subset_open hv ho
  filter_upwards [h r hr] with j hj
  filter_upwards [hj] with x hx hxs
  have hdist : dist (T j x + -t j) x ≤ r := by
    rw [dist_eq_norm,← sub_eq_add_neg]
    exact (hx hxs).le
  exact hsub (mem_cthickening_of_dist_le _ _ _ _ hxs hdist)

end Crossing.Contact
end
