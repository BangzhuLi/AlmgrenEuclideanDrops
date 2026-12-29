module

public import Frontier.CouplingError
public import Frontier.MaxCoupling

@[expose] public section

/-! Global comparison from geometric data. The proof maximizes the linear
cost on a compact class once, before quantifying over the regularization
parameter. No convergence of optimal maps is asserted. -/
open Set Filter MeasureTheory
open scoped NNReal ENNReal Topology ContDiff
noncomputable section
namespace Crossing.Contact

variable {n : ℕ} {τ : Measure (Model.X n)} {K E : Set (Model.X n)}
    {l c B ρ : ℝ} {N : Model.X n → Model.X n} {g : Model.X n → ℝ}

/-- Existence of the comparison plan with zero error, for every bounded
competitor of equal volume and finite variational perimeter. -/
theorem global_comparison_of_atlas (hn : 1 ≤ n) (hk : Model.body K)
    (hg : ContDiff ℝ 2 g) (hconv : ConvexOn ℝ K g)
    (hatlas : BoundaryAtlas K (fun x => l - g x) c B ρ)
    (hN : ContDiff ℝ 2 N) (houter : ∀ y v, Outer K y v → N y = v)
    (hgauss : SmoothGaussLaw K N volume τ)
    (he : Bornology.IsBounded E) (hf : Model.finitePerimeter E) (hmass : volume E = volume K) :
    ∃ π, Model.coupling K E π ∧ Integrable (Model.linearCost g) π ∧
      0 ≤ (Model.perimeter E).toReal - (Model.perimeter K).toReal +
        ∫ z, Model.linearCost g z ∂π := by
  obtain ⟨hK,hc,hi⟩ := hk
  have hd : 1 ≤ Module.finrank ℝ (Model.X n) := by
    simpa only [Model.X,finrank_euclideanSpace_fin] using hn
  let _ : Nontrivial (Model.X n) := Module.nontrivial_of_finrank_pos (R := ℝ) hd
  obtain ⟨x,hx⟩ := hi
  have hx' : K ∈ 𝓝[≠] x :=
    mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hx)
  obtain ⟨y,hy,hyx⟩ := Filter.nonempty_of_mem (inter_mem hx' self_mem_nhdsWithin)
  obtain ⟨R,hR⟩ := he.exists_norm_le
  have hRb (z : Model.X n) (hz : z ∈ E) : ‖z‖ ≤ R.toNNReal :=
    (hR z hz).trans (Real.le_coe_toNNReal _)
  obtain ⟨_,d,hd'⟩ := coupling_error_of_atlas hK hc ⟨x,hx⟩ he hf hRb hmass.symm hd hy
    (interior_subset hx) (show y ≠ x from hyx) hg hconv hatlas hN houter hgauss
  obtain ⟨π,hπ,hcost,hmax⟩ := maximize_coupling_of_mass hK he hf.1 hg hmass
  refine ⟨π,hπ,hcost,coupling_of_quadratic_error (d := d) ?_⟩
  intro δ hδ
  obtain ⟨ν,hν,_,hbound⟩ := hd' δ hδ
  exact hbound.trans (add_le_add le_rfl (hmax ν hν))

/-- The remaining geometric obligations. The formula only sees the body
and its outer normal, and the atlas only sees the prescribed curvature.
There is no competitor or transport plan in either input. -/
theorem comparison_of_geometry
    (hatlas : ∀ (f : Model.X n → ℝ) (S : Set (Model.X n)) (a : ℝ),
      ContDiff ℝ ∞ f → ConvexOn ℝ univ f → Model.stationary f S a →
      ∃ c B ρ, BoundaryAtlas S (fun x => a - f x) c B ρ)
    (hgeom : ∀ (f : Model.X n → ℝ) (S : Set (Model.X n)) (a : ℝ),
      ContDiff ℝ ∞ f → ConvexOn ℝ univ f → Model.stationary f S a →
      ∃ (V : Model.X n → Model.X n) (σ : Measure (Model.X n)),
        ContDiff ℝ 2 V ∧ (∀ y v, Outer S y v → V y = v) ∧ SmoothGaussLaw S V volume σ) :
    Model.comparison n := by
  intro hn g K l hg hc hst E he hf hm
  obtain ⟨c,B,ρ,hat⟩ := hatlas g K l hg hc hst
  obtain ⟨N,σ,hN,hout,hG⟩ := hgeom g K l hg hc hst
  exact global_comparison_of_atlas (le_trans (by decide : 1 ≤ 2) hn) hst.1
    (hg.of_le (by norm_num)) (hc.subset (subset_univ _) hst.1.2.1) hat hN hout hG he hf hm

end Crossing.Contact
end
