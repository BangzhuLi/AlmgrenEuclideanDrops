module

public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Frontier.Model
public import Frontier.Optimality

@[expose] public section

/-! Recover the graph coupling and its linear cost from a transport defined
almost everywhere on the body. No Lipschitz regularity is required of Y. -/
open MeasureTheory Filter
open scoped Topology
noncomputable section
namespace Crossing.Contact

theorem coupling_of_push {n : ℕ} {K E : Set (Model.X n)} {g : Model.X n → ℝ}
    {Y : Model.X n → Model.X n} (hk : IsCompact K) (hg : ContDiff ℝ 2 g)
    (hy : AEMeasurable Y (volume.restrict K))
    (hp : (volume.restrict K).map Y = volume.restrict E)
    (hi : IntegrableOn (fun x => inner ℝ (gradient g x) (Y x - x)) K volume) :
    ∃ π, Model.coupling K E π ∧ Integrable (Model.linearCost g) π ∧
      (∫ z, Model.linearCost g z ∂π) = ∫ x in K, inner ℝ (gradient g x) (Y x - x) := by
  have hm : AEMeasurable (fun x => (x, Y x)) (volume.restrict K) :=
    (continuousOn_id.aemeasurable hk.measurableSet).prodMk hy
  have hD : ContDiff ℝ 1 (fderiv ℝ g) := hg.fderiv_right le_rfl
  have hc : Continuous (Model.linearCost g) := by
    unfold Model.linearCost
    simp only [inner_gradient_left]
    exact (hD.continuous.comp continuous_fst).clm_apply (continuous_snd.sub continuous_fst)
  let π := OT.graphPlan (volume.restrict K) Y
  have hl : AEStronglyMeasurable (Model.linearCost g) π := hc.aestronglyMeasurable
  let _ : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.mpr hk.measure_lt_top.ne
  refine ⟨π, ⟨?_,?_,?_⟩, (integrable_map_measure hl hm).mpr hi, integral_map hm hl⟩
  · unfold π OT.graphPlan
    infer_instance
  · exact (AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hm).trans
      Measure.map_id
  · exact (AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable hm).trans hp

/-- A common bound up to a quadratic error suffices at every positive scale. -/
theorem coupling_of_quadratic_error {a b d : ℝ}
    (h : ∀ δ : ℝ, 0 < δ → -d * δ^2 ≤ a + b) : 0 ≤ a + b := by
  have ht : Tendsto (fun δ : ℝ => -d * δ^2) (𝓝[>] 0) (𝓝 (-d * (0:ℝ)^2)) :=
    tendsto_const_nhds.mul (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id |>.pow 2)
  simpa only [zero_pow (by decide : (2:ℕ) ≠ 0), mul_zero] using
    le_of_tendsto ht (show ∀ᶠ δ : ℝ in 𝓝[>] 0, -d * δ^2 ≤ a+b by
      filter_upwards [self_mem_nhdsWithin] with δ hδ using h δ hδ)

end Crossing.Contact
end
