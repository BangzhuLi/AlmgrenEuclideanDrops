module

public import Frontier.BodyPerimeter
public import Frontier.LevelDomain

@[expose] public section

/-! Uniform perimeter and a.e. membership from two-sided signed inclusions. -/
open Set Filter MeasureTheory Metric LiMath.Analysis
open MeasureTheory.Measure
open scoped Topology ContDiff NNReal ENNReal Pointwise
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K : Set (Model.X n)} {p u x : Model.X n} {r t b : ℝ}
variable {g : Model.X n → ℝ} {v a : ℝ}

variable {S : ℕ → Set (Model.X n)} {d : ℕ → ℝ}

theorem perimeter_bound_inball (hk : Model.body K)
    (hr : 0 < r) (hp : closedBall p r ⊆ K) :
    (Model.perimeter K).toReal ≤ (volume K).toReal * (n : ℝ) / (r/2) := by
  let W : Model.X n → Model.X n := fun y => y - p
  have hw : ContDiff ℝ 1 W := contDiff_id.sub contDiff_const
  have hout : ∀ x u, Outer K x u → r/2 < inner ℝ u (W x) := by
    intro x u h
    have hb : p + r • u ∈ K := by
      apply hp
      rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul_of_nonneg hr.le,h.2.1,mul_one]
    have hl := h.2.2 _ hb
    rw [inner_sub_right,inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,h.2.1] at hl
    unfold W
    rw [inner_sub_right]
    linarith only [hl,hr]
  have hdiv : traceDiv W = fun _ => (n : ℝ) := by
    funext x
    have hd : HasFDerivAt W (ContinuousLinearMap.id ℝ (Model.X n)) x :=
      (hasFDerivAt_id (𝕜 := ℝ) x).sub_const p
    rw [traceDiv,hd.fderiv]
    simp [Model.X]
  have hle := perimeter_le_of_outward hk hw (half_pos hr) hout
  rw [hdiv,setIntegral_const,smul_eq_mul,Measure.real] at hle
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) hle

theorem signed_sandwich_ae (hn : 1 ≤ n) (hk : Model.body K)
    (hd : Tendsto d atTop (𝓝 0))
    (hlo : ∀ j, {x | signedSupport K x ≤ -d j} ⊆ S j)
    (hhi : ∀ j, S j ⊆ {x | signedSupport K x ≤ d j}) :
    ∀ᵐ x ∂volume, ∀ᶠ j in atTop, x ∈ S j ↔ x ∈ K := by
  have ha : ∀ᵐ x ∂volume, x ∉ frontier K := by
    exact ae_iff.mpr (by simpa using hk.2.1.addHaar_frontier volume)
  filter_upwards [ha] with x hx
  rcases lt_or_gt_of_ne (mt (signedSupport_zero_iff hn hk).mp hx) with hl|hr
  · filter_upwards [hd.eventually (gt_mem_nhds (neg_pos.mpr hl))] with j hj
    exact iff_of_true (hlo j (show signedSupport K x ≤ -d j by linarith))
      ((signedSupport_nonpos_iff hn hk).mp hl.le)
  · filter_upwards [hd.eventually (gt_mem_nhds hr)] with j hj
    exact iff_of_false (fun h => hj.not_ge (hhi j h))
      (fun h => hr.not_ge ((signedSupport_nonpos_iff hn hk).mpr h))

end Crossing.Contact
end
