module

public import Frontier.StationaryGeometry
public import Frontier.NormalExtension

@[expose] public section
open Set Filter
open scoped ContDiff Topology
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K : Set (Model.X n)} {g φ : Model.X n → ℝ}
  {x v : Model.X n} {a : ℝ} {V : Model.X n → Model.X n}

/-- The normal is determined on the skin and can be extended smoothly
away from it. This does not use any bound on the perimeter. -/
theorem geometric_normal (h : StationaryGeometry g K a) :
    ∃ V : Model.X n → Model.X n, ContDiff ℝ 2 V ∧ ∀ y v, Outer K y v → V y = v := by
  classical
  let b := frontier K
  have hb : IsCompact b := h.1.1.of_isClosed_subset isClosed_frontier h.1.1.isClosed.frontier_subset
  let N : Model.X n → Model.X n := fun y =>
    if hy : y ∈ b then (frontier_outer h.1.1.isClosed h.1.2.1 h.1.2.2 hy).choose else 0
  have hn (y) (hy : y ∈ b) : Outer K y (N y) := by
    rw [show N y = _ from dite_eq_left hy]
    exact (frontier_outer h.1.1.isClosed h.1.2.1 h.1.2.2 hy).choose_spec
  have hloc (x) (hx : x ∈ b) :
      ∃ F, ContDiffAt ℝ 2 F x ∧ ∀ᶠ y in 𝓝[b] x, F y = N y := by
    obtain ⟨U,φ,hu,hxU,hφ,_,hr,_⟩ := h.2 x hx
    refine ⟨Model.normal φ,level_normal_C2
      ((hφ.contDiffAt (hu.mem_nhds hxU)).of_le (by norm_num)) (hr x hxU).2,?_⟩
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hu.mem_nhds hxU),self_mem_nhdsWithin]
      with y hyU hy
    exact (level_patch h.1 hu hφ hr hyU).2.1 _ (hn y hy)
  obtain ⟨W,hW,he⟩ := normal_extension hb hloc
  refine ⟨W,hW,fun y v hv => ?_⟩
  have hy := outer_on_frontier hv
  obtain ⟨U,φ,hu,hyU,hφ,_,hr,_⟩ := h.2 y hy
  have hh := (level_patch h.1 hu hφ hr hyU).2.1
  exact (he hy).trans ((hh _ (hn y hy)).symm.trans (hh _ hv))

end Crossing.Contact
end
