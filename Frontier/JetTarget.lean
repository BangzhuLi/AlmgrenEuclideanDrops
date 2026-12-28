import Frontier.LocalJet

/-! On an arbitrary target set E, the specified Hessian can be restricted to
its own full-measure set. No assertion about its values off E is required. -/
open Set MeasureTheory Filter Metric
open scoped NNReal ENNReal Topology
noncomputable section
namespace Crossing.Contact
open Crossing.Alex
variable {n : ℕ} {ψ : Model.X n → ℝ} {S V E : Set (Model.X n)}
    {μ : Measure (Model.X n)} {v : Model.X n}

theorem DirectionalMeasureOn.density_on_target [IsLocallyFiniteMeasure μ]
    (hm : DirectionalMeasureOn V (gradient ψ) v v μ)
    (ho : IsOpen V) (hi : V ⊆ interior S) (hc : ConvexOn ℝ S ψ)
    {H : Model.X n → Model.X n →L[ℝ] Model.X n}
    (hh : ∀ᵐ x ∂volume.restrict E, HessianAt ψ (H x) x) :
    ∀ᵐ x ∂volume.restrict E, x ∈ V →
      (μ.rnDeriv volume x).toReal = inner ℝ v (H x v) := by
  obtain ⟨_,_,h⟩ := ae_convex_hessian_on volume hc
  have hs : ∀ᵐ y ∂volume, y ∈ V → y ∈ {z | DifferentiableAt ℝ ψ z} :=
    h.mono fun _ hy hV => (hy (hi hV)).1
  filter_upwards [hh,ae_restrict_of_ae (Measure.rnDeriv_lt_top μ volume),
    ae_restrict_of_ae ((Besicovitch.vitaliFamily volume).ae_tendsto_rnDeriv μ)]
    with x hx ht hl
  intro hxV
  rw [real_inner_comm]
  apply hm.density_eq (A := H x) (ho.mem_nhds hxV) hs
    (by rw [real_inner_comm]; exact hx.2.2.1 v) hx.2.1
  simpa only [Function.comp_def,Measure.real,ENNReal.toReal_div] using
    (ENNReal.tendsto_toReal ht.ne).comp (hl.comp (Besicovitch.tendsto_filterAt _ _))

theorem local_hessian_density (hc : ConvexOn ℝ S ψ)
    {H : Model.X n → Model.X n →L[ℝ] Model.X n}
    (hh : ∀ᵐ y ∂volume.restrict E, HessianAt ψ (H y) y)
    {x : Model.X n} (hx : x ∈ interior S) :
    ∃ r : ℝ, 0 < r ∧ ball x r ⊆ interior S ∧
      ∀ v : Model.X n, ∃ μ : Measure (Model.X n), μ.Regular ∧
        DirectionalMeasureOn (ball x r) (gradient ψ) v v μ ∧
        ∀ᵐ y ∂volume.restrict E, y ∈ ball x r →
          (μ.rnDeriv volume y).toReal = inner ℝ v (H y v) := by
  obtain ⟨r,hr,hs,h⟩ := convex_directional_local hc hx
  refine ⟨r,hr,hs,?_⟩
  intro v
  obtain ⟨μ,hμ,hm⟩ := h v
  let : μ.Regular := hμ
  exact ⟨μ,hμ,hm,hm.density_on_target isOpen_ball hs hc hh⟩

end Crossing.Contact
end
