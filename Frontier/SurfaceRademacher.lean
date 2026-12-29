module

public import Frontier.ChartSurface
public import Frontier.NormalFoot
public import Frontier.NullCharts

@[expose] public section

/-! Rademacher on the tangent charts, followed by projection. Applying
ambient Rademacher directly to the boundary would lose the entire surface. -/
open Set Filter Metric
open scoped Topology ContDiff
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K : Set (Model.X n)} {p q u x y : Model.X n} {r t : ℝ}

open MeasureTheory MeasureTheory.Measure

theorem chartCoordinate_surface (hp : Outer K p u) (w : tangentSpace u) :
    chartCoordinate hp.2.1 (chartSurface K p u w - p) = w := by
  apply Subtype.ext
  let f := fibreLevel K u (p + (w : Model.X n))
  change P u (p + (w : Model.X n) - f • u - p) = (w : Model.X n)
  have h₀ : inner ℝ u (w : Model.X n) = 0 := w.property
  rw [show p + (w : Model.X n) - f • u - p = (w : Model.X n) - f • u by abel,
    P_apply,inner_sub_right,h₀,real_inner_smul_right,real_inner_self_eq_norm_sq,hp.2.1]
  simp

theorem signedGradient_at_chart (hn : 1 ≤ n) (hk : Model.body K) (hr : 0 < r)
    (h : InnerSpheres K r) (hp : Outer K p u) {w : tangentSpace u}
    (hw : w ∈ ball 0 (r/4))
    (hd : DifferentiableAt ℝ (gradient (signedSupport K) ∘ chartSurface K p u) w)
    (hnear : chartSurface K p u w ∈ ball p (r/4)) :
    DifferentiableAt ℝ (gradient (signedSupport K)) (chartSurface K p u w) := by
  let x := chartSurface K p u w
  let V := gradient (signedSupport K)
  let A := chartCoordinate hp.2.1
  let W := fun y => A (normalFoot K y - p)
  have hx : x ∈ frontier K := (chartSurface_local hn hk h hp hr).1 w hw
  have hx' : normalFoot K x = x := normalFoot_frontier hn hk hx
  have he : W x = w := by unfold W; rw [hx']; exact chartCoordinate_surface hp w
  have hdπ := (normalFoot_derivative hn hk hr h hx).differentiableAt
  have hW : DifferentiableAt ℝ W x :=
    A.differentiableAt.comp x (hdπ.sub_const p)
  have hcomp : DifferentiableAt ℝ ((V ∘ chartSurface K p u) ∘ W) x :=
    (show DifferentiableAt ℝ (V ∘ chartSurface K p u) (W x) by rw [he]; exact hd).comp x hW
  refine hcomp.congr_of_eventuallyEq ?_
  have hloc : ∀ᶠ y in 𝓝 x, normalFoot K y ∈ ball p (r/4) :=
    hdπ.continuousAt.eventually (isOpen_ball.mem_nhds (hx'.symm ▸ hnear))
  have hpos : -(r/2) < signedSupport K x := by rw [signedSupport_frontier hn hk hx]; linarith
  filter_upwards [hloc,(isOpen_lt continuous_const (continuous_signedSupport hn hk)).eventually_mem hpos]
    with y hy ht
  obtain ⟨h₁,h₂⟩ := normalFoot_collar hn hk hr h ht
  change V y = V (chartSurface K p u (chartCoordinate hp.2.1 (normalFoot K y - p)))
  rw [(chartSurface_inverse hk h hp hr h₁ hy).2]
  exact h₂.symm

/-- Codimension-one almost everywhere, not ambient Lebesgue a.e. -/
theorem signedGradient_ae (hn : 1 ≤ n) (hk : Model.body K) (hr : 0 < r)
    (h : InnerSpheres K r) :
    ∀ᵐ x ∂(hausdorffMeasure ((n-1 : ℕ) : ℝ)).restrict (frontier K),
      DifferentiableAt ℝ (gradient (signedSupport K)) x := by
  rw [ae_restrict_iff' isClosed_frontier.measurableSet,ae_iff]
  let Q := fun y => DifferentiableAt ℝ (gradient (signedSupport K)) y
  have hd : hausdorffMeasure ((n-1 : ℕ) : ℝ) {y | y ∈ frontier K ∧ ¬ Q y} = 0 := by
    refine hausdorff_null_of_compact_local (hk.1.of_isClosed_subset isClosed_frontier
      (frontier_subset_closure.trans hk.1.isClosed.closure_subset)) ?_
    intro p hp
    obtain ⟨u,hu⟩ := frontier_outer hk.1.isClosed hk.2.1 hk.2.2 hp
    let U := ball p (r/4)
    refine ⟨U,ball_mem_nhds p (by positivity),?_⟩
    obtain ⟨_,hf,hv⟩ := chartSurface_local hn hk h hu hr
    have hs : frontier K ∩ U ⊆ chartSurface K p u '' ball 0 (r/4) := by
      intro y hy
      obtain ⟨hz,he⟩ := chartSurface_inverse hk h hu hr hy.1 hy.2
      exact ⟨_,hz,he⟩
    have hb := hausdorff_null_of_chart (Q := fun y => y ∈ U → Q y)
      isOpen_ball hf hv hs (fun w hw hw' => signedGradient_at_chart hn hk hr h hu hw hw')
    rw [tangentSpace_dim hu.2.1] at hb
    apply measure_mono_null _ hb
    intro y hy
    exact ⟨hy.1,fun hy' => hy.2 (hy' hy.1.2)⟩
  apply measure_mono_null _ hd
  intro x hx
  simp only [Set.mem_ofPred_eq, not_imp] at hx
  exact hx

end Crossing.Contact
end
