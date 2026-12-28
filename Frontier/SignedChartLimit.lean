import Frontier.ShiftPotential
import Frontier.FamilyChartLimit

/-! Lower bounds follow from coercivity. Normalization only enters
the rolling radius. Pressures refer to the original functions. -/
open Set Filter Metric LiMath.Analysis
open scoped Topology ContDiff NNReal
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K : Set (Model.X n)} {g : Model.X n → ℝ}
    {v R : ℝ} {S : ℕ → Set (Model.X n)} {f : ℕ → Model.X n → ℝ}

theorem convex_min_signed_estimates (hn : 2 ≤ n) (hv : 0 < v)
    (hg : Model.potential g) (hf : ∀ j, Model.potential (f j))
    (hdom : ∀ j x, g x ≤ f j x) (hm : ∀ j, Model.convexMin (f j) v (S j))
    (hsub : ∀ j, S j ⊆ closedBall 0 R)
    (hlim : TendstoUniformlyOn f g atTop (closedBall 0 (3*R+1))) :
    ∃ (r M : ℝ) (L : ℝ≥0), 0 < r ∧ (∀ j, InnerSpheres (S j) r) ∧
      (∀ j, ∀ x ∈ S j, |surfacePressure (S j) (f j) - f j x| ≤ M) ∧
      ∀ j, LipschitzOnWith L (f j) (S j) := by
  obtain ⟨p,hp⟩ := (hm 0).1.2.2.mono interior_subset
  have hR := dist_nonneg.trans (mem_closedBall.mp (hsub 0 hp))
  obtain ⟨B,hB,_,hb⟩ := convex_family_bound (fun j => (hf j).1) hg.1 hlim
  obtain ⟨c,hc⟩ := potential_bddBelow hg
  have hnn (j : ℕ) (x) : 0 ≤ f j x + -c := by
    have ha : c ≤ g x := hc (mem_range_self x)
    linarith [hdom j x]
  obtain ⟨r,hr,hu⟩ := uniform_rolling_radius hn hv hR (add_nonneg hB (abs_nonneg c))
  have hi (j) := hu 0 (fun x => f j x + -c) (S j)
    (drop_potential_add_const (hf j) (-c)).1 (hnn j) (convex_min_add_const (hf j) (hm j) (-c))
    (hsub j) (fun x hx => add_le_add ((le_abs_self _).trans (hb j x
      (closedBall_subset_closedBall (by linarith) hx))) (neg_le_abs c))
  refine ⟨r,((n-1 : ℕ):ℝ)*(18/r)+2*B,(2*B/(1/2)).toNNReal,hr,hi,?_,?_⟩
  · exact fun j => pressure_variation_bound (by omega) hv (hf j) (hm j) hr (hi j)
      (fun x hx => hb j x (closedBall_subset_closedBall (by linarith) (hsub j hx)))
  · exact fun j => (convex_family_lipschitz hR (hf j).1 (hb j)).mono (hsub j)

theorem classical_chart_limit_of_majorant (hn : 2 ≤ n) (hv : 0 < v)
    (hg : Model.potential g) (hm : Model.convexMin g v K)
    (hf : ∀ j, Model.potential (f j)) (hm' : ∀ j, Model.convexMin (f j) v (S j))
    (hdom : ∀ j x, g x ≤ f j x) (hsub : ∀ j, S j ⊆ closedBall 0 R)
    (hlim : ∀ B, TendstoUniformlyOn f g atTop (closedBall 0 B))
    (hd : Tendsto (fun j => hausdorffDist (S j) K) atTop (𝓝 0)) :
    ClassicalChartLimit K S g f := by
  have hn' : 1 ≤ n := by omega
  obtain ⟨r,M,L,hr,hi',hM,hL⟩ :=
    convex_min_signed_estimates hn hv hg hf hdom hm' hsub (hlim _)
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
