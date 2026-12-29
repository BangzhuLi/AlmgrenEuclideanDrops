module

public import Frontier.EulerCharts

@[expose] public section

/-! Control in ambient cylinder coordinates. -/
open Set Filter MeasureTheory Metric LiMath.Analysis
open MeasureTheory.Measure
open scoped Topology ContDiff NNReal ENNReal Pointwise
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K : Set (Model.X n)} {p u x : Model.X n} {r t b : ℝ}
variable {g : Model.X n → ℝ} {v a : ℝ}

theorem chart_normal_lipschitz (hn : 1 ≤ n) (hk : Model.body K)
    (hr : 0 < r) (hs : InnerSpheres K r) (hp : Outer K p u) (hb : 0 ≤ b) :
    let z := fun y => chartCoordinate hp.2.1 (y-p)
    let t := fun y => inner ℝ u (y-p)
    let X := fun y => chartSurface K p u (z y)
    let N := gradient (signedSupport K)
    LipschitzOnWith (4 + b.toNNReal * (6/r).toNNReal)
      (fun y => X y + t y • N (X y))
      {y | z y ∈ ball (0 : tangentSpace u) (r/4) ∧ |t y| ≤ b} := by
  intro z t X N
  obtain ⟨hS,hX,hN⟩ := chartSurface_local hn hk hs hp hr
  apply LipschitzOnWith.of_dist_le_mul
  rintro x ⟨hx,htx⟩ y ⟨hy,_⟩
  have hz : dist (z x) (z y) ≤ dist x y := by
    simpa [z] using (chart_projection_nonexpansive p hp.2.1).dist_le_mul x y
  have h₁ : dist (X x) (X y) ≤ 3 * dist x y := by
    have H := hX.dist_le_mul _ hx _ hy
    change dist (X x) (X y) ≤ _ * dist (z x) (z y) at H
    exact H.trans (by push_cast; gcongr)
  have h₂ : dist (N (X x)) (N (X y)) ≤ (6/r) * dist x y := by
    have H := hN.dist_le_mul _ hx _ hy
    change dist (N (X x)) (N (X y)) ≤ _ * dist (z x) (z y) at H
    rw [Real.coe_toNNReal _ (by positivity)] at H
    exact H.trans (by gcongr)
  have ht : |t x - t y| ≤ dist x y := by
    unfold t
    rw [← inner_sub_right,sub_sub_sub_cancel_right,dist_eq_norm]
    simpa only [hp.2.1,one_mul] using abs_real_inner_le_norm u (x-y)
  have hu : ‖N (X y)‖ = 1 := by
    have h : signedSupport K (X y) = 0 := signedSupport_frontier hn hk (hS _ hy)
    exact ((signed_collar hn hk hr hs).2.1 (X y) (by change -(r/2) < signedSupport K (X y); linarith)).1
  refine (dist_add_add_le _ _ _ _).trans ?_
  rw [NNReal.coe_add,NNReal.coe_mul,Real.coe_toNNReal _ hb,
    Real.coe_toNNReal _ (by positivity)]
  push_cast
  have h₃ := dist_triangle (t x • N (X x)) (t x • N (X y)) (t y • N (X y))
  rw [dist_eq_norm (t x • N (X x)) (t x • N (X y)),← smul_sub,norm_smul,
    Real.norm_eq_abs,← dist_eq_norm,dist_eq_norm (t x • N (X y)) (t y • N (X y)),
    ← sub_smul,norm_smul,Real.norm_eq_abs,hu,mul_one] at h₃
  have h₄ := mul_le_mul htx h₂ dist_nonneg hb
  linarith only [h₁,h₃,h₄,ht]

end Crossing.Contact
end
