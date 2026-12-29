module

public import Frontier.SlopeTight
public import Frontier.LevelDomain

@[expose] public section

/-! Uniform bounds on the slopes of any fixed compact source core under
signed inner collars. No upper curvature bounds are involved. -/
open Set Filter MeasureTheory Metric
open scoped Topology NNReal ENNReal
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian
variable {n : ℕ} {K T : Set (Model.X n)}
  {S : ℕ → Set (Model.X n)} {η : ℕ → ℝ}

theorem core_inner_radius (hn : 1 ≤ n) (hk : Model.body K)
    (hη : Tendsto η atTop (𝓝 0)) (hlo : ∀ j, {z | signedSupport K z ≤ -η j} ⊆ S j)
    (hc : IsCompact T) (ht : T ⊆ interior K) :
    ∃ t : ℝ, 0 < t ∧ ∀ᶠ j in atTop, ∀ x ∈ T, closedBall x t ⊆ S j := by
  rcases T.eq_empty_or_nonempty with h|h
  · rw [h]
    exact ⟨1,one_pos,Eventually.of_forall (by simp)⟩
  obtain ⟨w,hw,hmax⟩ := hc.exists_isMaxOn h (continuous_signedSupport hn hk).continuousOn
  have hw' : signedSupport K w < 0 := by
    refine lt_of_le_of_ne ((signedSupport_nonpos_iff hn hk).mpr (interior_subset (ht hw))) ?_
    intro he
    exact ((signedSupport_zero_iff hn hk).mp he).2 (ht hw)
  let t := -signedSupport K w / 2
  have hp : 0 < t := half_pos (neg_pos.mpr hw')
  refine ⟨t,hp,?_⟩
  filter_upwards [hη.eventually (gt_mem_nhds hp)] with j hj
  intro x hx y hy
  apply hlo
  have hl := (signedSupport_lipschitz hn hk).dist_le_mul y x
  rw [NNReal.coe_one,one_mul,Real.dist_eq] at hl
  have hz := (le_abs_self _).trans (hl.trans (mem_closedBall.mp hy))
  change signedSupport K y ≤ -η j
  unfold t at hj hz
  linarith only [hj,hz,show signedSupport K x ≤ signedSupport K w from hmax hx]

theorem core_slope_inball {K : Set (Model.X n)} {u : Model.X n → Model.X n}
    {x : Model.X n} {r t : ℝ} (hk : Model.body K) (hr : K ⊆ closedBall 0 r)
    (hu : Supports (envelope K) u K) (δ : ℝ) (ht : 0 < t) (hi : closedBall x t ⊆ K) :
    ‖slope (envelope K) u δ x‖ ≤ r / (2*t) := by
  have hx := hi (mem_closedBall_self ht.le)
  have hr' : 0 ≤ r := dist_nonneg.trans (mem_closedBall.mp (hr hx))
  let p := slope (envelope K) u δ x
  change ‖p‖ ≤ _
  by_cases hp : p = 0
  · rw [hp,norm_zero]; positivity
  have hpn := norm_pos_iff.mpr hp
  have hy : x + (t / ‖p‖) • p ∈ K := by
    apply hi
    rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,
      Real.norm_of_nonneg (by positivity),div_mul_cancel₀ _ hpn.ne']
  have h := envelope_slope_chord_le hk.1 hk.2.1 hr hu δ hx hy
  change 2 * inner ℝ p (x + (t / ‖p‖) • p - x) ≤ r at h
  rw [add_sub_cancel_left,real_inner_smul_right,real_inner_self_eq_norm_sq,
    sq,← mul_assoc (t / ‖p‖),div_mul_cancel₀ _ hpn.ne'] at h
  rw [le_div_iff₀ (by positivity)]
  exact le_trans (le_of_eq (by ring)) h

end Crossing.Contact
end
