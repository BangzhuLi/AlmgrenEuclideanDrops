import Frontier.AlignedPlanLimit
import Frontier.OriginalLayerFamily
import Frontier.OriginalFixedLimit

/-! A common comparison constant is fixed before the target. This form
of the limiting estimate uses the variational perimeter measure. -/
open Set Filter Metric MeasureTheory LiMath.Analysis
open scoped Topology ENNReal NNReal
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian Crossing.Alex Alignment
variable {n : ℕ} {K : Set (Model.X n)} {g : Model.X n → ℝ} {v R c M r : ℝ}
  {S : ℕ → Set (Model.X n)} {f : ℕ → Model.X n → ℝ} {χ : ℕ → ℕ} {b e : ℕ → ℝ}

def HasLimitLayer (g : Model.X n → ℝ) (K : Set (Model.X n)) (v : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ E : Set (Model.X n), Model.finitePerimeter E →
    volume E = ENNReal.ofReal v → IntegrableOn id E →
    ∃ (π : Measure (Model.X n × Model.X n)) (t : Model.X n),
      Model.coupling K E π ∧ (∀ z, planCost π t ≤ planCost π z) ∧
      let F := (fun y => y-t) '' E
      ∃ ν, IsPerimeterMeasure F ν ∧
        (∫ z, min 1 (‖z.2-z.1-t‖^2) ∂π) + volume.real (symmDiff F K)^2 +
          (∫ y, (min 1 (infDist y (frontier K)))^2 ∂ν) +
          (∫ y in symmDiff F K, min 1 (infDist y (frontier K))) ≤ C * Model.gap g K E

theorem SelectedBodies.layer_of_original_family (h : SelectedBodies g v f S χ K R)
    (hn : 2 ≤ n) (hg : Model.potential g) (hv : 0 < v)
    (hr : 0 < r) (hr' : r ≤ 1) (hc : 0 < c)
    (ha : OriginalFamily K v c M r R (S ∘ χ) (f ∘ χ) b e) : HasLimitLayer g K v := by
  have hn' : 1 ≤ n := by omega
  obtain ⟨C,hC,hb⟩ := ha.aligned_perimeter hn' hv hr hr' h.radius hc
  obtain ⟨L,u,hu,hfix⟩ := h.original_pairs hn hg
  refine ⟨C,hC,?_⟩
  intro E he hvol hi
  obtain ⟨hlim,⟨φ,H,U,hjet⟩,hall⟩ := hfix E he hvol hi
  have hf : volume E ≠ ⊤ := hvol.trans_ne ENNReal.ofReal_ne_top
  have hp : volume E ≠ 0 := hvol.trans_ne (ENNReal.ofReal_pos.mpr hv).ne'
  obtain ⟨μ,hμ,_⟩ := exists_unique_perimeterMeasure hn' he hf
  let _ : IsFiniteMeasure μ := ⟨hμ.total.trans_lt he.2⟩
  let Y := fun j => gradient (φ j) ∘ slope (envelope (S (χ j))) (u j) 0
  have hy (j) : AEMeasurable (Y j) (volume.restrict (S (χ j))) :=
    (gradient_measurable _).comp_aemeasurable (hu j).2.2.1
  have hj (j) := ((hb j E he (hvol.trans (ha.mass j).symm) hi).2
    (u j) (L j) (hu j).2.1 (hu j).1).2 _ _ _ (hjet j)
  choose t hmin using fun j => (hj j).1
  have hgraph (j) : total (S (χ j)) E (Y j) μ (t j) ≤
      C * graphDeficit (f (χ j)) (S (χ j)) E (Y j) := by
    have hd := ((hall φ H U hjet).1 j).1.2.2.2.2
    exact (((hj j).2 _ (hmin j)).1 μ hμ).trans (mul_le_mul_of_nonneg_left hd hC.le)
  obtain ⟨ν,t₀,hν,hopt,hb'⟩ := aligned_plan_limit
    (S := S ∘ χ) (Y := Y) (u := t) hn' ha.limit_body (fun j => (ha.stationarity j).1)
    h.hausdorff he.1 hf hp hi (fun j => uniform_convex (h.smoothing.uniform (χ j)))
    hlim hy (fun j => (hjet j).push) hmin hC.le hgraph
  refine ⟨ν.toMeasure,t₀,hν,hopt,μ.map (fun y => y-t₀),hμ.recenter t₀,?_⟩
  have heq := centered hn' ha.limit_body he.1 id μ t₀
  simp only [total,cost] at heq
  unfold planCost at hb'
  linarith only [hb',heq]

end Crossing.Contact
end
