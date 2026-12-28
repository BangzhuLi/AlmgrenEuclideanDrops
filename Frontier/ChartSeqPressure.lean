import Frontier.ChartSeqLimit
import Frontier.PressureChart

/-! Identify the limiting pressure from the Hessian at a single
base point of the moving family of tangent charts. -/
open Set Filter Metric MeasureTheory LiMath.Analysis
open scoped Topology ContDiff NNReal ENNReal
noncomputable section
namespace Crossing.Contact

theorem chart_trace_tendsto {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]
    [FiniteDimensional ℝ T] {H : ℕ → T →L[ℝ] T} {A : T →L[ℝ] T}
    (h : Tendsto H atTop (𝓝 A)) :
    Tendsto (fun i => LinearMap.trace ℝ T (H i).toLinearMap)
      atTop (𝓝 (LinearMap.trace ℝ T A.toLinearMap)) := by
  let F : (T →L[ℝ] T) →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    ((LinearMap.trace ℝ T).comp LinearMap.toContinuousLinearMap.symm.toLinearMap)
  exact (F.continuous.tendsto _).comp h

variable {n : ℕ} {K : Set (Model.X n)} {g : Model.X n → ℝ}
  {r v M s β : ℝ} {p u : Model.X n} {L : ℝ≥0}
variable {S : ℕ → Set (Model.X n)} {f : ℕ → Model.X n → ℝ} {q : ℕ → Model.X n}

theorem chart_sequence_pressure_tendsto (hn : 1 ≤ n) (hv : 0 < v)
    (hg : Model.potential g) (hm : Model.convexMin g v K)
    (hf : ∀ j, Model.potential (f j)) (hm' : ∀ j, Model.convexMin (f j) v (S j))
    (hr : 0 < r) (hi' : ∀ j, InnerSpheres (S j) r) (hq : ∀ j, Outer (S j) (q j) u)
    (hi : InnerSpheres K r) (hp : Outer K p u)
    (hvalue : Tendsto (fun j => f j (q j)) atTop (𝓝 (g p))) (hs : 0 < s)
    (hH : TendstoUniformlyOn (fun j => fderiv ℝ (gradient (tangentHeight (S j) (q j) u)))
        (fderiv ℝ (gradient (tangentHeight K p u))) atTop (ball (0 : tangentSpace u) s)) :
    Tendsto (fun j => surfacePressure (S j) (f j)) atTop (𝓝 (surfacePressure K g)) := by
  have h0 : (0 : tangentSpace u) ∈ ball 0 s := mem_ball_self hs
  have h := (chart_trace_tendsto (hH.tendsto_at h0)).add hvalue
  rw [← pressure_at_graph_origin hn hv hg hm hr hi hp]
  refine h.congr' (Eventually.of_forall fun j => ?_)
  exact pressure_at_graph_origin hn hv (hf j) (hm' j) hr (hi' j) (hq j)

end Crossing.Contact
end