import Frontier.CenteredOffsets
import Crossing.Papers.EuclideanSharp

/-! R53, ordinary Theorem 8. Both estimates are uniform in the target
at each fixed source body. Its center, not the target center, is fixed at zero. -/
open Set MeasureTheory
open scoped ENNReal
noncomputable section
namespace Crossing.Papers.EuclideanDrops
open Crossing.Contact

theorem stability (n : ℕ) : Model.stability n := by
  intro hn g m v K hu hv hm hc
  have hg := uniform_potential hu
  obtain ⟨c,hc',hgap,_,hsharp⟩ := shape hn hv hg hm.1 (convex_min_global hn hv hg hm)
  obtain ⟨A,hA,hoff⟩ := uniform_centered_offsets hn hv hu hm hc
  constructor
  · refine ⟨c,A * (1 + (Real.sqrt c)⁻¹),hc',by positivity,?_⟩
    intro E he hi
    exact ⟨hgap E he hi,center_rate_of_offsets hA hc' (hgap E he hi) (hoff E he hi)⟩
  intro p b hp hp' hb
  obtain ⟨E,_,he,_,hi,_,_,_,h⟩ := hsharp p b 1 hp hp' hb one_pos
  exact ⟨E,he,hi,h⟩

end Crossing.Papers.EuclideanDrops
end
