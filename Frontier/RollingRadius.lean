import Frontier.BodyPerimeter
import Frontier.ChartSurface
import Frontier.RollingCapScale

/-! A uniform supporting width comes from one cap of fixed height
in an orthogonal direction. This avoids using any inradius of K. -/
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff NNReal ENNReal Pointwise
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K E : Set (Model.X n)} {g : Model.X n → ℝ}
  {v r R B C b : ℝ} {p u o : Model.X n}

theorem width_of_cap_spread (hn : 2 ≤ n) (hk : Model.body K) (hs : CapSpread K b 1)
    (v : Model.X n) : b/2 * ‖v‖ ≤ bodySupport K v + bodySupport K (-v) := by
  by_cases hz : v = 0
  · obtain ⟨x,hx⟩ := hk.2.2.mono interior_subset
    simpa [hz] using add_le_add (le_bodySupport hk hx v) (le_bodySupport hk hx (-v))
  have hp := norm_pos_iff.mpr hz
  let e := ‖v‖⁻¹ • v
  have he : ‖e‖ = 1 := by
    unfold e
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),
      inv_mul_cancel₀ hp.ne']
  let _ : Nontrivial (tangentSpace e) := Module.finrank_pos_iff.mp (by
    rw [tangentSpace_dim he]; omega)
  obtain ⟨w,hw⟩ := exists_ne (0 : tangentSpace e)
  have hw' : 0 < ‖(w : Model.X n)‖ := norm_pos_iff.mpr fun h => hw (Subtype.ext h)
  let u := ‖(w : Model.X n)‖⁻¹ • (w : Model.X n)
  have hu : ‖u‖ = 1 := by
    unfold u
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hw'),inv_mul_cancel₀ hw'.ne']
  have hue : inner ℝ u e = 0 := by
    have h : inner ℝ e (w : Model.X n) = 0 := w.2
    unfold u
    rw [real_inner_smul_left,real_inner_comm,h,mul_zero]
  obtain ⟨x,hx,y,hy,_,_,hxy⟩ := hs u e hu he hue (1/2) (by norm_num) (by norm_num)
  have hscale := mul_le_mul_of_nonneg_left hxy hp.le
  rw [← real_inner_smul_left,show ‖v‖ • e = v from smul_inv_smul₀ hp.ne' v,
    inner_sub_right] at hscale
  have hy' := le_bodySupport hk hy (-v)
  rw [inner_neg_left] at hy'
  linarith only [hscale,le_bodySupport hk hx v,hy']

/-- Uniformity in both the outer direction and the source body. -/
theorem inner_spheres_of_cap_spread_explicit (hn : 2 ≤ n) (hk : Model.body K)
    (hb : 0 < b) (hs : CapSpread K b 1) :
    InnerSpheres K (min (b^2/8) (2*b) / 8) := by
  have hm : 0 < min (b^2/8) (2*b) := lt_min (by positivity) (by positivity)
  have hv := bodySupport_convex hk
  apply inner_spheres_of_support hk (by positivity)
  refine support_sub_norm_convexOn hm (by positivity : (0:ℝ) < 4 * 1 / b)
    (bodySupport_hom hk) hv ?_ (continuousOn_univ.mp (hv.continuousOn isOpen_univ)) ?_
  · intro u e hu he hue s hs₁ hs₂
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)).trans
      (cap_spread_second_difference hk hb hs u e hu he hue s hs₁ hs₂)
  intro v
  linarith only [width_of_cap_spread hn hk hs v,
    mul_le_mul_of_nonneg_right (min_le_right (b^2/8) (2*b)) (norm_nonneg v)]

theorem common_radius_of_inner_comparison (hn : 2 ≤ n) (hC : 0 ≤ C) :
    ∃ r : ℝ, 0 < r ∧ ∀ K : Set (Model.X n), Model.body K →
      (∀ E ⊆ K, Convex ℝ E →
        Model.perimeter K ≤ Model.perimeter E + ENNReal.ofReal C * volume (K \ E)) →
      InnerSpheres K r := by
  let b := 2 / Real.sqrt ((C+1)^2 * (C+1+2*(n : ℝ)))
  have hb : 0 < b := by unfold b; positivity
  refine ⟨min (b^2/8) (2*b) / 8,by positivity,?_⟩
  intro K hk hinner
  exact inner_spheres_of_cap_spread_explicit hn hk hb
    (cap_spread_of_gain_explicit hk (body_perimeter_lt_top hk) hC hinner
      (cap_test_gain (by omega) hk hC))

end Crossing.Contact
end
