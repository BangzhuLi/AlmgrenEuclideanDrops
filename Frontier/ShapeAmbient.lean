import Frontier.GraphCoercive

/-! A graph support inequality gives an ambient quadratic bound for
every point of the body nearby, including non-boundary points. -/
open Set Filter Metric
open scoped Topology
noncomputable section
namespace Crossing.Contact

variable {n : ℕ} {K : Set (Model.X n)} {r c : ℝ} {q u p w y : Model.X n}

private theorem graph_support_scalar {a b d e : ℝ} (hc : 0 < c) (hr : 0 < r)
    (hb : 0 ≤ b) (hd : 0 ≤ d) (he : 0 ≤ e)
    (h₁ : b + c*a^2 ≤ 2*e) (h₂ : d ≤ 3*a+b) (h₃ : e ≤ r) :
    (36/c + 8*r)⁻¹ * d^2 ≤ e := by
  have hx : a^2 ≤ 2*e/c := (le_div_iff₀ hc).mpr (by linarith only [h₁,hb])
  have hy : d^2 ≤ (3*a + 2*e)^2 := pow_le_pow_left₀ hd
    (by linarith only [h₁,h₂,mul_nonneg hc.le (sq_nonneg a)]) 2
  rw [inv_mul_le_iff₀ (by positivity : 0 < 36/c + 8*r)]
  rw [add_mul,div_mul_eq_mul_div,show 36*e/c = 18*(2*e/c) by ring]
  linarith only [hy,hx,mul_le_mul_of_nonneg_right h₃ he,sq_nonneg (3*a-2*e)]

theorem graph_support_ambient (hn : 1 ≤ n) (hk : Model.body K)
    (hr : 0 < r) (hi : InnerSpheres K r) (hq : Outer K q u)
    (hc : 0 < c)
    (h : let U := tangentHeight K q u
         let D := ball (0 : tangentSpace u) (r/8)
         ∀ x ∈ D, ∀ y ∈ D, U x + inner ℝ (gradient U x) (y-x) + c*‖y-x‖^2 ≤ U y)
    (hp : Outer K p w) (hy : y ∈ K)
    (h₀ : dist p q < r/16) (h₁ : ‖y-p‖ < r/16) :
    (36/c + 8*r)⁻¹ * ‖y-p‖^2 ≤ inner ℝ w (p-y) := by
  let U := tangentHeight K q u
  let S := chartSurface K q u
  let a := chartCoordinate hq.2.1 (p-q)
  let b := chartCoordinate hq.2.1 (y-q)
  let t := -inner ℝ u (y-q)
  have hx : ‖y-q‖ < r/8 := by
    rw [← dist_eq_norm]
    rw [← dist_eq_norm] at h₁
    exact (dist_triangle _ p _).trans_lt (by linarith)
  have ht : t < r/4 := by
    have h' := abs_real_inner_le_norm u (y-q)
    rw [hq.2.1,one_mul,abs_le] at h'
    unfold t
    linarith
  have ha : a ∈ ball (0 : tangentSpace u) (r/8) := by
    rw [mem_ball,dist_zero_right]
    have h' : ‖a‖^2 ≤ ‖p-q‖^2 := P_contract_sq hq.2.1 _
    rw [dist_eq_norm] at h₀
    exact (le_of_sq_le_sq h' (norm_nonneg _)).trans_lt (by linarith)
  have hb : b ∈ ball (0 : tangentSpace u) (r/8) := by
    rw [mem_ball,dist_zero_right]
    have h' : ‖b‖^2 ≤ ‖y-q‖^2 := P_contract_sq hq.2.1 _
    exact (le_of_sq_le_sq h' (norm_nonneg _)).trans_lt hx
  have hD : ball (0 : tangentSpace u) (r/8) ⊆ ball 0 (r/4) :=
    ball_subset_ball (by linarith)
  have hpa : S a = p := (chartSurface_inverse hk hi hq hr (outer_on_frontier hp)
    (mem_ball.mpr (by linarith))).2
  have hyb : q + (b : Model.X n) - t • u = y := by
    have hb' : (b : Model.X n) = y-q-inner ℝ u (y-q) • u := rfl
    unfold t
    rw [hb',neg_smul]
    abel
  have hgap : 0 ≤ t-U b := sub_nonneg.mpr ((fibre_region hk hi hq hr
    (tangentHeight_base_mem q (hD hb)) ht).1.mp (by rw [hyb];exact hy))
  let z := gradient U a
  let W := Real.sqrt (1 + ‖z‖^2)
  obtain ⟨hW₂,hN,_⟩ := tangentHeight_normal hn hk hr hi hq (hD ha)
  have hW : 0 < W := by unfold W; positivity
  have hW' : W ≤ 2 := by
    unfold W
    exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num; exact hW₂⟩
  have hw : w = W⁻¹ • (u + (z : Model.X n)) := by
    change gradient (signedSupport K) (S a) = W⁻¹ • (u + (z : Model.X n)) at hN
    rwa [hpa,signedSupport_gradient_outer hn hk hr hi hp] at hN
  have he : inner ℝ (u + (z : Model.X n)) (p-y) =
      t - U a - inner ℝ z (b-a) := by
    have hsa : p = q + (a : Model.X n) - U a • u := hpa.symm
    have hzu : inner ℝ (z : Model.X n) u = 0 := (real_inner_comm _ _).trans z.2
    rw [hsa,← hyb,inner_add_left,Submodule.coe_inner]
    simp only [inner_sub_right,inner_add_right,real_inner_smul_right,
      real_inner_self_eq_norm_sq,hq.2.1,
      show inner ℝ u (a : Model.X n) = 0 from a.2,
      show inner ℝ u (b : Model.X n) = 0 from b.2,hzu,Submodule.coe_sub]
    ring
  have he₀ : 0 ≤ inner ℝ w (p-y) := by
    rw [← neg_sub,inner_neg_right];exact neg_nonneg.mpr (hp.2.2 y hy)
  refine graph_support_scalar (a := ‖b-a‖) hc hr hgap (norm_nonneg _) he₀ ?_ ?_ ?_
  · have h' : t-U a-inner ℝ z (b-a) = W * inner ℝ w (p-y) := by
      rw [hw,real_inner_smul_left,he,mul_inv_cancel_left₀ hW.ne']
    have h'' : U a + inner ℝ z (b-a) + c*‖b-a‖^2 ≤ U b := h a ha b hb
    linarith only [h',h'',mul_le_mul_of_nonneg_right hW' he₀]
  · have hsb : y - S b = -(t-U b) • u := by
      have hsb' : S b = q + (b : Model.X n) - U b • u := rfl
      rw [← hyb,hsb',neg_smul (t-U b),sub_smul]
      abel
    have hdist := (chartSurface_local hn hk hi hq hr).2.1.norm_sub_le (hD hb) (hD ha)
    change ‖S b-S a‖ ≤ _ at hdist
    rw [hpa] at hdist
    have h' := norm_sub_le_norm_sub_add_norm_sub y (S b) p
    rw [hsb,norm_smul,Real.norm_eq_abs,abs_neg,abs_of_nonneg hgap,hq.2.1,mul_one] at h'
    norm_num at hdist
    change ‖S b-p‖ ≤ 3*‖b-a‖ at hdist
    rw [add_comm]
    exact h'.trans (add_le_add le_rfl hdist)
  · have h' := real_inner_le_norm w (p-y)
    rw [hp.2.1,one_mul,norm_sub_rev] at h'
    linarith

end Crossing.Contact
end
