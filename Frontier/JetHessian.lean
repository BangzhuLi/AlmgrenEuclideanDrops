import Frontier.JetDensity

/-! Read off each quadratic component from the same Alexandrov field. -/
open Set Filter Metric MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {U : Set (Model.X n)} {Y : Model.X n → Model.X n}
    {v w x : Model.X n} {A : Model.X n →L[ℝ] Model.X n}
    {μ : Measure (Model.X n)} {f : Model.X n → ℝ}

variable [IsLocallyFiniteMeasure μ] {ψ : Model.X n → ℝ}

/-- No absolute continuity assumption on the distributional derivative.
Only its Radon-Nikodym density is identified here. -/
theorem DirectionalMeasureOn.hessian_density
    (hm : DirectionalMeasureOn U (gradient ψ) v v μ)
    (hu : IsOpen U) (H : Model.X n → Model.X n →L[ℝ] Model.X n)
    (hh : ∀ᵐ x ∂volume.restrict U, Crossing.Alex.HessianAt ψ (H x) x) :
    ∀ᵐ x ∂volume.restrict U,
      (μ.rnDeriv volume x).toReal = inner ℝ v (H x v) := by
  have h := (ae_restrict_iff' hu.measurableSet).mp hh
  have hs : ∀ᵐ y ∂volume, y ∈ U → y ∈ {z | DifferentiableAt ℝ ψ z} :=
    h.mono fun _ hy hu => (hy hu).1
  apply (ae_restrict_iff' hu.measurableSet).mpr
  have ht := hm.ae_density hu hs H (by
    filter_upwards [h] with x hx
    intro hxU
    exact ⟨by rw [real_inner_comm]; exact (hx hxU).2.2.1 v,(hx hxU).2.1⟩)
  filter_upwards [ht] with x hx
  intro hxU
  exact (hx hxU).trans (real_inner_comm _ _)

end Crossing.Contact
end
