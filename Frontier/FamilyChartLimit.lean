import Frontier.FamilyPressureLimit
import Frontier.UniformCharts

/-! Paper I, Lemma 8.1, after selection in the Hausdorff metric.
All charts live in fixed affine tangent planes. -/
open Set Filter Metric LiMath.Analysis
open scoped Topology ContDiff
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K : Set (Model.X n)} {g : Model.X n → ℝ}
    {v R : ℝ} {S : ℕ → Set (Model.X n)} {f : ℕ → Model.X n → ℝ}

def ClassicalChartLimit (K : Set (Model.X n)) (S : ℕ → Set (Model.X n))
    (g : Model.X n → ℝ) (f : ℕ → Model.X n → ℝ) : Prop :=
  Tendsto (fun j => surfacePressure (S j) (f j)) atTop (𝓝 (surfacePressure K g)) ∧
  ∃ (δ : ℝ) (I : Finset (frontier K)) (u : frontier K → Model.X n), 0 < δ ∧
    (∀ i : frontier K, Outer K i (u i) ∧ CoversPatch K i (u i) δ ∧
      ConvergesChartC2 K S i (u i) δ ∧
      let D := ball (0 : tangentSpace (u i)) δ
      let U := tangentHeight K i (u i)
      let H := fderiv ℝ (gradient U)
      (∀ β : ℝ, 0 < β → β < 1 → ∃ C : ℝ, 0 ≤ C ∧
        ∀ x ∈ D, ∀ y ∈ D, ‖H x - H y‖ ≤ C * ‖x-y‖ ^ β) ∧
      ∀ w ∈ D, traceDiv (graphSlopeFlux ∘ gradient U) w +
        g (chartSurface K i (u i) w) = surfacePressure K g) ∧
    (∀ x ∈ frontier K, ∃ i ∈ I, dist x (i : Model.X n) < δ/2) ∧
    ∀ᶠ j in atTop,
      (∀ x ∈ frontier (S j), ∃ i ∈ I, dist x (i : Model.X n) < δ) ∧
      ∀ i : frontier K, CoversPatch (S j) i (u i) δ

theorem classical_chart_limit (hn : 2 ≤ n) (hv : 0 < v)
    (hg : Model.potential g) (hm : Model.convexMin g v K)
    (hf : ∀ j, Model.potential (f j)) (hm' : ∀ j, Model.convexMin (f j) v (S j))
    (hnn : ∀ j x, 0 ≤ f j x) (hsub : ∀ j, S j ⊆ closedBall 0 R)
    (hlim : ∀ B, TendstoUniformlyOn f g atTop (closedBall 0 B))
    (hd : Tendsto (fun j => hausdorffDist (S j) K) atTop (𝓝 0)) :
    ClassicalChartLimit K S g f := by
  have hn' : 1 ≤ n := by omega
  obtain ⟨r,M,L,hr,hi',hM,hL⟩ :=
    convex_min_family_estimates hn hv hg hf hnn hm' hsub (hlim _)
  have hi := convex_min_limit_spheres hn hv hg hm (fun j => (hm' j).1) hi' hd
  have hδ : 0 < r/8 := by positivity
  have hδ' : r/8 < r/4 := by linarith
  obtain ⟨I,u,h,hI,hJ⟩ := convex_min_finite_C2_charts hn hv hg hm hf hm'
    hr hi' hd hM hL hδ le_rfl
  refine ⟨convex_min_pressure_convergence hn hv hg hm hf hm' hr hi' hd hM hL hsub (hlim _),
    r/8,I,u,hδ,?_,hI,hJ⟩
  intro i
  obtain ⟨ho,hp,hc⟩ := h i
  refine ⟨ho,hp,hc,fun _ hβ hβ' =>
    convex_min_graph_hessian_holder hn' hv hg hm hr hi ho hδ' hβ hβ',?_⟩
  exact fun w hw => ((convex_min_graph_classical_of_radius hn' hv hg hm hr hi ho).2
    w (ball_subset_ball hδ'.le hw)).1

end Crossing.Contact
end
