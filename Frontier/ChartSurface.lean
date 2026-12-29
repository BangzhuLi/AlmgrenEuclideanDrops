module

public import Frontier.ConvexCharts
public import Frontier.ChordEstimate
public import Frontier.DistanceGradient

@[expose] public section

/-! Charts with the induced norm on the actual tangent hyperplane. -/
open Set Filter Metric
open scoped Topology ContDiff
open scoped NNReal
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K : Set (Model.X n)} {p q u x y : Model.X n} {r t : ℝ}

def tangentSpace (u : Model.X n) : Submodule ℝ (Model.X n) :=
  LinearMap.ker (innerSL ℝ u).toLinearMap

def chartSurface (K : Set (Model.X n)) (p u : Model.X n) (w : tangentSpace u) : Model.X n :=
  p + (w : Model.X n) - fibreLevel K u (p + (w : Model.X n)) • u

def chartCoordinate (hu : ‖u‖ = 1) : Model.X n →L[ℝ] tangentSpace u :=
  ((P u).codRestrict (tangentSpace u) (fun x => P_tangent hu x)).toContinuousLinearMap

theorem tangentSpace_dim (hu : ‖u‖ = 1) :
    Module.finrank ℝ (tangentSpace u) = n - 1 := by
  have hne : (innerSL ℝ u).toLinearMap ≠ 0 := by
    intro he
    have hz : inner ℝ u u = 0 := DFunLike.congr_fun he u
    rw [real_inner_self_eq_norm_sq,hu,one_pow] at hz
    exact one_ne_zero hz
  have ht := Module.Dual.finrank_ker_add_one_of_ne_zero hne
  change Module.finrank ℝ (tangentSpace u) + 1 = Module.finrank ℝ (Model.X n) at ht
  rw [show Module.finrank ℝ (Model.X n) = n by simp [Model.X]] at ht
  omega

theorem chartSurface_local (hn : 1 ≤ n) (hk : Model.body K) (h : InnerSpheres K r) (hp : Outer K p u)
    (hr : 0 < r) :
    (∀ w ∈ ball (0 : tangentSpace u) (r/4), chartSurface K p u w ∈ frontier K) ∧
    LipschitzOnWith 3 (chartSurface K p u) (ball 0 (r/4)) ∧
    LipschitzOnWith (Real.toNNReal (6/r))
      (gradient (signedSupport K) ∘ chartSurface K p u) (ball 0 (r/4)) := by
  have hb (w : tangentSpace u) (hw : w ∈ ball 0 (r/4)) :
      p + (w : Model.X n) ∈ ball p (r/4) := by
    rw [mem_ball,dist_eq_norm,add_sub_cancel_left]
    exact (show ‖w‖ < _ by simpa using hw)
  have hs (w : tangentSpace u) (hw : w ∈ ball 0 (r/4)) :
      chartSurface K p u w ∈ frontier K := (fibre_top hk h hp hr (hb w hw)).2
  have hl : LipschitzOnWith 3 (chartSurface K p u) (ball 0 (r/4)) := by
    obtain ⟨_,_,_,hl,_⟩ := fibre_slopes hk h hp hr
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    have he := hl _ (hb y hy) _ (hb x hx)
    rw [add_sub_add_left_eq_sub] at he
    rw [dist_eq_norm,dist_eq_norm]
    change _ ≤ (↑(3 : NNReal) : ℝ) * ‖(x : Model.X n) - (y : Model.X n)‖
    simp only [chartSurface,sub_sub_sub_comm,add_sub_add_left_eq_sub,← sub_smul]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul,hp.2.1,Real.norm_eq_abs,mul_one]
    norm_num
    linarith only [he]
  refine ⟨hs,hl,?_⟩
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  have he := (signed_collar hn hk hr h).2.2
  have hm (z) (hz : z ∈ ball (0 : tangentSpace u) (r/4)) :
      -(r/2) < signedSupport K (chartSurface K p u z) := by
    rw [signedSupport_frontier hn hk (hs z hz)]
    linarith
  have hc := hl.dist_le_mul x hx y hy
  rw [dist_eq_norm,dist_eq_norm] at hc
  norm_num at hc
  rw [dist_eq_norm,dist_eq_norm,Real.coe_toNNReal _ (by positivity : 0 ≤ 6/r)]
  refine (he _ (hm x hx) _ (hm y hy)).trans ?_
  change _ ≤ 6/r * ‖(x : Model.X n) - (y : Model.X n)‖
  exact (mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ 2/r)).trans_eq (by ring)


theorem chartSurface_inverse (hk : Model.body K) (h : InnerSpheres K r) (hp : Outer K p u)
    (hr : 0 < r) (hy : y ∈ frontier K) (hnear : y ∈ ball p (r/4)) :
    chartCoordinate hp.2.1 (y-p) ∈ ball 0 (r/4) ∧
    chartSurface K p u (chartCoordinate hp.2.1 (y-p)) = y := by
  let z := chartCoordinate hp.2.1 (y-p)
  let t := inner ℝ u (y-p)
  have hproj : (z : Model.X n) = y - p - t • u := rfl
  have horth : inner ℝ u (z : Model.X n) = 0 := P_tangent hp.2.1 _
  have ht : |t| ≤ ‖y-p‖ := by
    simpa only [hp.2.1,one_mul] using abs_real_inner_le_norm u (y-p)
  rw [mem_ball,dist_eq_norm] at hnear
  have hz : ‖(z : Model.X n)‖ < r/4 := by
    have hh : ‖(z : Model.X n)‖^2 ≤ ‖y-p‖^2 := P_contract_sq hp.2.1 _
    exact (le_of_sq_le_sq hh (norm_nonneg _)).trans_lt hnear
  have he : p + (z : Model.X n) + t • u = y := by rw [hproj]; abel
  have heq := (((rolling_chart hk h hp hr).2.2.2.2.2.2 z horth hz).2 t
    (ht.trans_lt hnear)).2.mp (by rw [he]; exact hy)
  refine ⟨?_,?_⟩
  · rw [mem_ball,dist_zero_right]; exact hz
  · change p + (z : Model.X n) - fibreLevel K u (p + (z : Model.X n)) • u = y
    rwa [heq,neg_smul,← sub_eq_add_neg] at he

end Crossing.Contact
end
