import Frontier.SelectedCharts
import Frontier.GraphCoercive

/-! Stability of a chart support inequality by uniform convergence of
the Hessians alone. Estimates are on a fixed open disc, with no loss
of domain and no common modulus of the Hessians as input. -/
open Set Filter Metric MeasureTheory LiMath.Analysis
open scoped Topology ContDiff NNReal ENNReal
noncomputable section
namespace Crossing.Contact

private theorem shape_uniform_bound {X Y : Type*} [NormedAddCommGroup Y]
    {F : ℕ → X → Y} {f : X → Y} {D : Set X} {δ : ℝ}
    (h : TendstoUniformlyOn F f atTop D) (hδ : 0 < δ) :
    ∀ᶠ j in atTop, ∀ z ∈ D, ‖f z - F j z‖ < δ := by
  simpa only [dist_eq_norm] using Metric.tendstoUniformlyOn_iff.mp h _ hδ

section Difference
variable {T : Type*} [NormedAddCommGroup T] [InnerProductSpace ℝ T] [FiniteDimensional ℝ T]
  {D : Set T} {U V : T → ℝ} {c : ℝ}

/-- The supporting paraboloid loses only the C² perturbation size. -/
theorem graph_support_perturbation
    (hD : Convex ℝ D) (hc : 0 < c)
    (hu : ∀ x ∈ D, DifferentiableAt ℝ U x ∧ DifferentiableAt ℝ (gradient U) x)
    (hv : ∀ x ∈ D, DifferentiableAt ℝ V x ∧ DifferentiableAt ℝ (gradient V) x)
    (hs : ∀ x ∈ D, ∀ y ∈ D, U x + inner ℝ (gradient U x) (y-x) + c*‖y-x‖^2 ≤ U y)
    (hH : ∀ x ∈ D, ‖fderiv ℝ (gradient U) x - fderiv ℝ (gradient V) x‖ ≤ c/2) :
    ∀ x ∈ D, ∀ y ∈ D, V x + inner ℝ (gradient V x) (y-x) + (c/2)*‖y-x‖^2 ≤ V y := by
  let F := U - V
  let W := gradient U - gradient V
  have hd (z) (hz : z ∈ D) : DifferentiableAt ℝ W z :=
    (hu z hz).2.sub (hv z hz).2
  have hW (z) (hz : z ∈ D) : ‖fderiv ℝ W z‖ ≤ c/2 := by
    unfold W
    rw [fderiv_sub (hu z hz).2 (hv z hz).2]
    exact hH z hz
  have hF (z) (hz : z ∈ D) :
      fderiv ℝ F z = InnerProductSpace.toDual ℝ T (W z) := by
    unfold F W
    rw [Pi.sub_apply,map_sub,toDual_gradient,toDual_gradient,fderiv_sub (hu z hz).1 (hv z hz).1]
  intro x hx y hy
  let E := D ∩ closedBall x ‖y-x‖
  have hE : Convex ℝ E := hD.inter (convex_closedBall x _)
  have hE₁ : x ∈ E := ⟨hx,mem_closedBall_self (norm_nonneg _)⟩
  have hE₂ : y ∈ E := ⟨hy,by rw [mem_closedBall,dist_eq_norm]⟩
  have hf (z) (hz : z ∈ E) : DifferentiableAt ℝ F z :=
    (hu z hz.1).1.sub (hv z hz.1).1
  have hmod (z) (hz : z ∈ E) : ‖fderiv ℝ F z - fderiv ℝ F x‖ ≤ c/2 * ‖y-x‖ := by
    rw [hF z hz.1,hF x hx,← map_sub,LinearIsometryEquiv.norm_map]
    refine (hD.norm_image_sub_le_of_norm_fderiv_le hd hW hx hz.1).trans ?_
    exact mul_le_mul_of_nonneg_left (by rw [← dist_eq_norm]; exact mem_closedBall.mp hz.2)
      (half_pos hc).le
  have hh := hE.norm_image_sub_le_of_norm_fderiv_le' hf hmod hE₁ hE₂
  rw [Real.norm_eq_abs,hF x hx,InnerProductSpace.toDual_apply_apply] at hh
  simp only [F,W,Pi.sub_apply,inner_sub_left] at hh
  linarith only [(abs_le.mp hh).2,hs x hx y hy]

end Difference

variable {n : ℕ} {K : Set (Model.X n)} {g : Model.X n → ℝ}
    {r v c M : ℝ} {p u : Model.X n} {L : ℝ≥0}
    {S : ℕ → Set (Model.X n)} {f : ℕ → Model.X n → ℝ} {q : ℕ → Model.X n}

/-- The center in each body is its own support point in the fixed
normal direction. The chart radius is independent of that direction. -/
theorem common_direction_graph_support (hn : 1 ≤ n) (hv : 0 < v)
    (hg : Model.potential g) (hm : Model.convexMin g v K)
    (hf : ∀ j, Model.potential (f j)) (hm' : ∀ j, Model.convexMin (f j) v (S j))
    (hr : 0 < r) (hi' : ∀ j, InnerSpheres (S j) r) (hq : ∀ j, Outer (S j) (q j) u)
    (hM : ∀ j, ∀ x ∈ S j, |surfacePressure (S j) (f j) - f j x| ≤ M)
    (hL : ∀ j, LipschitzOnWith L (f j) (S j))
    (hi : InnerSpheres K r) (hp : Outer K p u)
    (hc : 0 < c) (hquad : QuadraticSupport K c)
    (hlim : TendstoUniformlyOn (fun j => tangentHeight (S j) (q j) u)
      (tangentHeight K p u) atTop (ball (0 : tangentSpace u) (r/4))) :
    ∀ᶠ j in atTop,
      let V := tangentHeight (S j) (q j) u
      let D := ball (0 : tangentSpace u) (r/8)
      ∀ x ∈ D, ∀ y ∈ D, V x + inner ℝ (gradient V x) (y-x) + (c/2)*‖y-x‖^2 ≤ V y := by
  have hs : r/8 < r/4 := by linarith
  have hH := (chart_sequence_C2_tendsto hn hv hg hm hf hm' hr hi' hq hM hL hi hp hlim hs).2
  have hD : ball (0 : tangentSpace u) (r/8) ⊆ ball 0 (r/4) := ball_subset_ball hs.le
  have hreg {A : Set (Model.X n)} {z : Model.X n} {G : Model.X n → ℝ}
      (hG : Model.potential G) (hA : Model.convexMin G v A)
      (hI : InnerSpheres A r) (ho : Outer A z u) (x) (hx : x ∈ ball 0 (r/8)) :
      DifferentiableAt ℝ (tangentHeight A z u) x ∧
      DifferentiableAt ℝ (gradient (tangentHeight A z u)) x := by
    have h₁ := (tangentHeight_regular hA.1 hr hI ho).2.1
    have h₂ := convex_min_graph_gradient_C1 hn hv hG hA hr hI ho
    exact ⟨(h₁.differentiableOn one_ne_zero).differentiableAt (isOpen_ball.mem_nhds (hD hx)),
      (h₂.differentiableOn one_ne_zero).differentiableAt (isOpen_ball.mem_nhds (hD hx))⟩
  filter_upwards [shape_uniform_bound (Y := tangentSpace u →L[ℝ] tangentSpace u) hH (half_pos hc)] with j hj
  intro V D
  apply graph_support_perturbation (convex_ball _ _) hc (hreg hg hm hi hp)
    (hreg (hf j) (hm' j) (hi' j) (hq j))
  · exact fun x hx y hy => tangentHeight_strong_support hn hm.1 hr hi hp hc hquad
      x (hD hx) y (hD hy)
  · exact fun x hx => (hj x hx).le

end Crossing.Contact
end
