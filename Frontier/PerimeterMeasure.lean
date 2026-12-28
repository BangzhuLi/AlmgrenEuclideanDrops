import Frontier.LocalFluxMeasure

/-! The local variational perimeter determines the spatial marginal
uniquely among all finite Borel measures. -/
open Set MeasureTheory Filter Metric LiMath.Analysis
open scoped Topology ENNReal
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {E K O : Set (Model.X n)}
  {σ : Measure (Model.X n × Model.X n)} {V : Model.X n → Model.X n}

def IsPerimeterMeasure (E : Set (Model.X n)) (μ : Measure (Model.X n)) : Prop :=
  ∀ O : Set (Model.X n), IsOpen O → μ O = Model.perimeterIn E O

theorem FluxBoundary.first (hs : FluxBoundary E σ) (he : Model.finitePerimeter E) :
    IsPerimeterMeasure E (σ.map Prod.fst) :=
  fun _ hO => (hs.perimeterIn_eq he hO).symm

variable {μ ν : Measure (Model.X n)}

theorem IsPerimeterMeasure.total (h : IsPerimeterMeasure E μ) :
    μ univ = Model.perimeter E := h univ isOpen_univ

theorem IsPerimeterMeasure.unique (h : IsPerimeterMeasure E μ)
    (g : IsPerimeterMeasure E ν) (he : Model.finitePerimeter E) : μ = ν := by
  let : IsFiniteMeasure μ := ⟨h.total.trans_lt he.2⟩
  let : IsFiniteMeasure ν := ⟨g.total.trans_lt he.2⟩
  ext S
  rw [S.measure_eq_iInf_isOpen μ,S.measure_eq_iInf_isOpen ν]
  congr! 4 with U h₁ h₂
  exact (h U (by assumption)).trans (g U (by assumption)).symm

theorem exists_unique_perimeterMeasure (hn : 1 ≤ n)
    (he : Model.finitePerimeter E) (hv : volume E ≠ ⊤) :
    ∃! μ, IsPerimeterMeasure E μ := by
  obtain ⟨σ,hs⟩ := exists_fluxBoundary hn he hv
  exact ⟨_,hs.first he,fun _ h => h.unique (hs.first he) he⟩

end Crossing.Contact
end
