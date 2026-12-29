module

public import Frontier.ExtendSupport

@[expose] public section

/-! A quadratic upper remainder controls the distance between any two
supporting slopes on the interior. No continuity of the slopes is assumed. -/

open Set Filter
open scoped NNReal Topology
namespace Crossing.Contact

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  {K : Set X} {F : X → ℝ} {C : ℝ≥0}

/-- Test the two planes in opposite directions. Taking a step slightly
larger than the base distance also handles equal base points and C = 0. -/
theorem quadratic_slope_local {x y v w : X} {r : ℝ}
    (hx : Metric.ball x r ⊆ interior K) (hy : Metric.ball y r ⊆ interior K)
    (hd : dist x y < r)
    (hv : ∀ z ∈ K, F x + inner ℝ v (z-x) ≤ F z)
    (hw : ∀ z ∈ K, F y + inner ℝ w (z-y) ≤ F z)
    (hu : ∀ z ∈ interior K, F z ≤ F x + inner ℝ v (z-x) + (C:ℝ)*‖z-x‖^2)
    (hu' : ∀ z ∈ interior K, F z ≤ F y + inner ℝ w (z-y) + (C:ℝ)*‖z-y‖^2) :
    dist v w ≤ 2 * (C:ℝ) * dist x y := by
  rw [dist_comm v w, dist_eq_norm w v]
  by_contra! h
  have hpos : 0 < ‖w-v‖ := lt_of_le_of_lt (by positivity) h
  have hsmall : ∀ᶠ s in 𝓝 (dist x y), 2 * (C:ℝ) * s < ‖w-v‖ :=
    (continuousAt_const.mul continuousAt_id).eventually (gt_mem_nhds h)
  have hright : ∀ᶠ s in 𝓝[>] (dist x y), dist x y < s := self_mem_nhdsWithin
  obtain ⟨s,hsd,hsr,hsc⟩ :=
    (hright.and (((eventually_lt_nhds hd).and hsmall).filter_mono nhdsWithin_le_nhds)).exists
  have hs : 0 < s := lt_of_le_of_lt dist_nonneg hsd
  let b : X := (s / ‖w-v‖) • (w-v)
  have hb : ‖b‖ = s := by
    unfold b
    rw [norm_smul, Real.norm_of_nonneg (div_pos hs hpos).le,
      div_mul_cancel₀ _ hpos.ne']
  have hip : inner ℝ (w-v) b = s * ‖w-v‖ := by
    unfold b
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp
  have hx' : b + x ∈ interior K := hx (by rw [Metric.mem_ball, dist_add_self_left, hb]; exact hsr)
  have hy' : -b + y ∈ interior K :=
    hy (by rw [Metric.mem_ball, dist_add_self_left, norm_neg, hb]; exact hsr)
  have h1 := (hw _ (interior_subset hx')).trans (hu _ hx')
  have h2 := (hv _ (interior_subset hy')).trans (hu' _ hy')
  have h3 : inner ℝ (w-v) (y-x) ≤ ‖w-v‖ * s := by
    apply (real_inner_le_norm _ _).trans
    apply mul_le_mul_of_nonneg_left _ hpos.le
    rw [← dist_eq_norm, dist_comm]
    exact hsd.le
  rw [add_sub_cancel_right, hb] at h1
  rw [add_sub_cancel_right, norm_neg, hb] at h2
  simp only [inner_sub_left, inner_sub_right, inner_add_right, inner_neg_right] at h1 h2 h3 hip
  linarith only [h1,h2,h3,hip,mul_lt_mul_of_pos_right hsc hs]

/-- A uniform quadratic upper bound relative to supporting planes gives
a 2C-Lipschitz estimate for arbitrary pairs of such slopes. Bisecting
segments propagates the local estimate without enlarging the constant. -/
theorem quadratic_support_lipschitz (hc : Convex ℝ K)
    (hex : ∀ x ∈ interior K, ∃ v : X, ∀ z ∈ K, F x + inner ℝ v (z-x) ≤ F z)
    (hup : ∀ x ∈ interior K, ∀ v : X, (∀ z ∈ K, F x + inner ℝ v (z-x) ≤ F z) →
      ∀ y ∈ interior K, F y ≤ F x + inner ℝ v (y-x) + (C:ℝ)*‖y-x‖^2)
    (x : X) (hx : x ∈ interior K) (y : X) (hy : y ∈ interior K) (v w : X)
    (hv : ∀ z ∈ K, F x + inner ℝ v (z-x) ≤ F z)
    (hw : ∀ z ∈ K, F y + inner ℝ w (z-y) ≤ F z) :
    dist v w ≤ 2 * (C:ℝ) * dist x y := by
  obtain ⟨rx,hrx,hbx⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
  obtain ⟨ry,hry,hby⟩ := Metric.isOpen_iff.mp isOpen_interior y hy
  let r := min rx ry
  have hr : 0 < r := lt_min hrx hry
  have aux (n : ℕ) (a b : X)
      (ha : Metric.ball a r ⊆ interior K) (hb : Metric.ball b r ⊆ interior K)
      (hd : dist a b < 2^n * r) (u t : X)
      (hu : ∀ z ∈ K, F a + inner ℝ u (z-a) ≤ F z)
      (ht : ∀ z ∈ K, F b + inner ℝ t (z-b) ≤ F z) :
      dist u t ≤ 2 * (C:ℝ) * dist a b := by
    induction n generalizing a b u t with
    | zero =>
      rw [pow_zero, one_mul] at hd
      exact quadratic_slope_local ha hb hd hu ht
        (hup a (ha (Metric.mem_ball_self hr)) u hu)
        (hup b (hb (Metric.mem_ball_self hr)) t ht)
    | succ n ih =>
      let m := midpoint ℝ a b
      have hm : Metric.ball m r ⊆ interior K := by
        intro z hz
        let d := z - m
        have hn : ‖d‖ < r := by simpa only [Metric.mem_ball, dist_eq_norm] using hz
        have ha' : d + a ∈ interior K := ha (by rw [Metric.mem_ball, dist_add_self_left]; exact hn)
        have hb' : d + b ∈ interior K := hb (by rw [Metric.mem_ball, dist_add_self_left]; exact hn)
        have he : z = midpoint ℝ (d+a) (d+b) := by
          have h := midpoint_vadd_midpoint (R := ℝ) d d a b
          rw [midpoint_self, vadd_eq_add, vadd_eq_add, vadd_eq_add] at h
          rw [← h]
          exact (sub_add_cancel z m).symm
        rw [he]
        exact hc.interior.midpoint_mem ha' hb'
      obtain ⟨p,hp⟩ := hex m (hm (Metric.mem_ball_self hr))
      have hleft : dist a m = dist a b / 2 := by
        unfold m
        rw [dist_left_midpoint, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
        ring
      have hright : dist m b = dist a b / 2 := by
        unfold m
        rw [dist_midpoint_right, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
        ring
      rw [pow_succ] at hd
      have hl := ih a m ha hm (by rw [hleft]; linarith only [hd]) u p hu hp
      have hrr := ih m b hm hb (by rw [hright]; linarith only [hd]) p t hp ht
      rw [hleft] at hl
      rw [hright] at hrr
      linarith only [dist_triangle u p t, hl, hrr]
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (dist x y / r) (by norm_num : (1:ℝ) < 2)
  exact aux n x y ((Metric.ball_subset_ball (min_le_left _ _)).trans hbx)
    ((Metric.ball_subset_ball (min_le_right _ _)).trans hby)
    ((div_lt_iff₀ hr).mp hn) v w hv hw

variable [FiniteDimensional ℝ X]

/-- Application to the lower envelope. The estimate concerns all
supporting slopes and does not require a preselected supporting field. -/
theorem slope_of_quadratic (hk : IsCompact K) (hc : Convex ℝ K)
    (hup : ∀ x ∈ interior K, ∀ v : X,
      (∀ z ∈ K, envelope K x + inner ℝ v (z-x) ≤ envelope K z) →
      ∀ y ∈ interior K, envelope K y ≤ envelope K x + inner ℝ v (y-x) + (C:ℝ)*‖y-x‖^2) :
    SlopeBound K (2*C) := by
  intro x hx y hy v w hv hw
  rw [NNReal.coe_mul, NNReal.coe_two]
  exact quadratic_support_lipschitz hc (fun _ h => envelope_support hk hc h)
    hup x hx y hy v w hv hw

end Crossing.Contact
