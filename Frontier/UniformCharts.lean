import Frontier.RollingChartLimit
import Frontier.UniformFrame
import Frontier.ChartSeqLimit

/-! Fixed affine C² graph charts for a family of convex minimizers.
The pressure oscillation and potential Lipschitz estimates are kept
explicit. No convergence of the pressure or of chart derivatives
is assumed. -/
open Set Filter Metric
open scoped Topology ContDiff NNReal
noncomputable section
namespace Crossing.Contact

variable {n : ℕ} {K : Set (Model.X n)} {g : Model.X n → ℝ}
    {r v M δ : ℝ} {p u : Model.X n} {L : ℝ≥0}
    {S : ℕ → Set (Model.X n)} {f : ℕ → Model.X n → ℝ}

theorem common_plane_regular {A : Set (Model.X n)} {q : Model.X n}
    (hs : Model.body A) (hr : 0 < r) (hi : InnerSpheres A r)
    (hq : Outer A q u) (hpq : dist p q < r/8)
    (h : ContDiffOn ℝ 2 (tangentHeight A q u) (ball 0 (r/4))) :
    ContDiffOn ℝ 2 (tangentHeight A p u) (ball 0 (r/8)) := by
  let a := chartCoordinate hq.2.1 (p-q)
  have hmap : MapsTo (fun w => w + a) (ball (0 : tangentSpace u) (r/8)) (ball 0 (r/4)) :=
    fun _ hw => (common_plane_shift hs hr hi hq hpq hw).1
  have hD : ContDiffOn ℝ 2 (fun w => w + a) (ball (0 : tangentSpace u) (r/8)) :=
    (contDiff_id.add contDiff_const).contDiffOn
  have h₁ : ContDiffOn ℝ 2 (fun w => tangentHeight A q u (w+a) + inner ℝ u (p-q))
      (ball (0 : tangentSpace u) (r/8)) :=
    (h.comp hD hmap).add contDiffOn_const
  exact h₁.congr fun _ hw => (common_plane_shift hs hr hi hq hpq hw).2

/-- Uniform convergence of values, gradients and Hessians in one
fixed affine chart over a ball in the limit tangent space. -/
def ConvergesChartC2 (K : Set (Model.X n)) (S : ℕ → Set (Model.X n))
    (p u : Model.X n) (ρ : ℝ) : Prop :=
  ContDiffOn ℝ 2 (tangentHeight K p u) (ball 0 ρ) ∧
  (∀ᶠ j in atTop, ContDiffOn ℝ 2 (tangentHeight (S j) p u) (ball 0 ρ)) ∧
  TendstoUniformlyOn (fun j => tangentHeight (S j) p u)
    (tangentHeight K p u) atTop (ball 0 ρ) ∧
  TendstoUniformlyOn (fun j => gradient (tangentHeight (S j) p u))
    (gradient (tangentHeight K p u)) atTop (ball 0 ρ) ∧
  TendstoUniformlyOn (fun j => fderiv ℝ (gradient (tangentHeight (S j) p u)))
    (fderiv ℝ (gradient (tangentHeight K p u))) atTop (ball 0 ρ)

theorem convex_min_chart_C2_fixed (hn : 2 ≤ n) (hv : 0 < v)
    (hg : Model.potential g) (hm : Model.convexMin g v K)
    (hf : ∀ j, Model.potential (f j)) (hm' : ∀ j, Model.convexMin (f j) v (S j))
    (hr : 0 < r) (hi' : ∀ j, InnerSpheres (S j) r)
    (hd : Tendsto (fun j => hausdorffDist (S j) K) atTop (𝓝 0))
    (hM : ∀ j, ∀ x ∈ S j, |surfacePressure (S j) (f j) - f j x| ≤ M)
    (hL : ∀ j, LipschitzOnWith L (f j) (S j))
    (hp : Outer K p u) :
    ConvergesChartC2 K S p u (r/8) := by
  have hn' : 1 ≤ n := by omega
  have hs : ∀ j, Model.body (S j) := fun j => (hm' j).1
  obtain ⟨c,hc,hq⟩ := convex_min_quadratic_support hn hv hg hm
  have hi := fixed_normal_limit_spheres hm.1 hs hi' hc hq hd
  obtain ⟨q,ho,ht,hlim⟩ := fixed_normal_charts hm.1 hs hr hi hi' hc hq hd hp
  obtain ⟨h₁,h₂⟩ := chart_sequence_C2_tendsto hn' hv hg hm hf hm' hr hi' ho hM hL
    hi hp hlim (show r/5 < r/4 by linarith)
  have hC := convex_min_graph_gradient_C1 hn' hv hg hm hr hi hp
  have hreg := (convex_min_graph_classical_of_radius hn' hv hg hm hr hi hp).1
  refine ⟨hreg.mono (ball_subset_ball (by linarith)),?_,
    common_plane_uniform hm.1 hs hr hi hi' hp ho hd ht,
    common_plane_derivatives hs hr hi' ho ht hC h₁ h₂⟩
  filter_upwards [ht.eventually (ball_mem_nhds p (show 0 < r/8 by positivity))] with j hj
  have hreg' := (convex_min_graph_classical_of_radius hn' hv (hf j) (hm' j)
    hr (hi' j) (ho j)).1
  exact common_plane_regular (hs j) hr (hi' j) (ho j)
    ((dist_comm _ _).trans_lt (mem_ball.mp hj)) hreg'

/-- A prescribed radius up to r/8 gives finitely many fixed charts
covering the limit and eventually every boundary in the sequence. -/
theorem convex_min_finite_C2_charts (hn : 2 ≤ n) (hv : 0 < v)
    (hg : Model.potential g) (hm : Model.convexMin g v K)
    (hf : ∀ j, Model.potential (f j)) (hm' : ∀ j, Model.convexMin (f j) v (S j))
    (hr : 0 < r) (hi' : ∀ j, InnerSpheres (S j) r)
    (hd : Tendsto (fun j => hausdorffDist (S j) K) atTop (𝓝 0))
    (hM : ∀ j, ∀ x ∈ S j, |surfacePressure (S j) (f j) - f j x| ≤ M)
    (hL : ∀ j, LipschitzOnWith L (f j) (S j))
    (hδ : 0 < δ) (hδ' : δ ≤ r/8) :
    ∃ (I : Finset (frontier K)) (u : frontier K → Model.X n),
      (∀ i : frontier K, Outer K i (u i) ∧ CoversPatch K i (u i) δ ∧
        ConvergesChartC2 K S i (u i) (r/8)) ∧
      (∀ x ∈ frontier K, ∃ i ∈ I, dist x (i : Model.X n) < δ/2) ∧
      ∀ᶠ j in atTop,
        (∀ x ∈ frontier (S j), ∃ i ∈ I, dist x (i : Model.X n) < δ) ∧
        ∀ i : frontier K, CoversPatch (S j) i (u i) δ := by
  obtain ⟨I,u,_,h,hI,hJ⟩ := convex_min_common_plane_cover hn hv hg hm
    (fun j => (hm' j).1) hr hi' hd hδ hδ'
  refine ⟨I,u,?_,hI,?_⟩
  · exact fun i => ⟨(h i).1,(h i).2.1,convex_min_chart_C2_fixed hn hv hg hm hf hm'
      hr hi' hd hM hL (h i).1⟩
  exact hJ.mono fun _ hj => ⟨hj.1,fun i => (hj.2 i).2.1⟩

end Crossing.Contact
end
