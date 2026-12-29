module

public import Frontier.LevelDomain

@[expose] public section

/-! Exact unnormalized mass matching by selecting the level of the smooth tube. -/
open Set Filter MeasureTheory Metric LiMath.Analysis
open MeasureTheory.Measure
open scoped Topology ContDiff NNReal ENNReal Pointwise
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K : Set (Model.X n)} {p u x : Model.X n} {r t b : ℝ}
variable {g : Model.X n → ℝ} {v a : ℝ}

variable {h T : ℝ} {f : Model.X n → ℝ}

/-- Select a level without a coarea formula. The constants used to sandwich
the set use a radius bound only on the original body. -/
theorem select_convex_tube (hn : 1 ≤ n) (hk : Model.body K)
    (hT : ∀ x ∈ K, ‖x‖ ≤ T) (hh : 0 < h)
    (hA : (2 + T^2/2)*h ≤ b) (hp : signedSupport K p < -b)
    (hf : Continuous f) (hc : ConvexOn ℝ univ f)
    (hd : ∀ x, signedSupport K x - h ≤ f x ∧
      f x ≤ signedSupport K x + h + (h/2)*‖x‖^2) :
    ∃ t ∈ Icc (-h) ((1 + T^2/2)*h),
      let S := {x | f x ≤ t}
      Model.body S ∧ volume S = volume K ∧
      {x | signedSupport K x ≤ -b} ⊆ S ∧ S ⊆ {x | signedSupport K x ≤ b} ∧
      ∀ x ∈ frontier S, |signedSupport K x| ≤ b := by
  have hb : 0 < b := lt_of_lt_of_le (by positivity) hA
  have hl (x) (hx : x ∈ K) :
      f x ≤ signedSupport K x + (1 + T^2/2)*h := by
    have he := pow_le_pow_left₀ (norm_nonneg x) (hT x hx) 2
    linarith only [(hd x).2,mul_le_mul_of_nonneg_left he hh.le]
  have ht : f p < -h := by
    have hk' := (signedSupport_nonpos_iff hn hk).mp (show signedSupport K p ≤ 0 by linarith)
    linarith only [hl p hk',hA,hp]
  have low : {x | f x ≤ -h} ⊆ K := by
    intro x hx
    exact (signedSupport_nonpos_iff hn hk).mp (by
      change f x ≤ -h at hx
      linarith only [hx,(hd x).1])
  have high : K ⊆ {x | f x ≤ (1 + T^2/2)*h} := by
    intro x hx
    exact (hl x hx).trans (add_le_of_nonpos_left ((signedSupport_nonpos_iff hn hk).mpr hx))
  have sub : {x | f x ≤ (1 + T^2/2)*h} ⊆ {x | signedSupport K x ≤ b} := by
    intro x hx
    change f x ≤ _ at hx
    change signedSupport K x ≤ b
    linarith only [(hd x).1,hx,hA]
  have hcomp := (signed_sublevel_compact hn hk b).of_isClosed_subset
    (isClosed_le hf continuous_const) sub
  have hab : -h ≤ (1 + T^2/2)*h := le_trans (neg_nonpos.mpr hh.le) (by positivity)
  obtain ⟨t,ht',hm⟩ := exists_equal_volume_convex_sublevel hf hc ht hcomp hab low high
  have hu : {x | f x ≤ t} ⊆ {x | signedSupport K x ≤ b} :=
    fun _ hx => sub (le_trans hx ht'.2)
  have hlow (x) (hx : signedSupport K x ≤ -b) : f x ≤ -h := by
    have hk' := (signedSupport_nonpos_iff hn hk).mp (hx.trans (neg_nonpos.mpr hb.le))
    linarith only [hl x hk',hx,hA]
  refine ⟨t,ht',convex_sublevel_body hf hc (ht.trans_le ht'.1) hcomp ht'.2,hm,
    fun x hx => (hlow x hx).trans ht'.1,hu,?_⟩
  intro x hx
  have he := level_frontier_value hf hx
  refine abs_le.mpr ⟨?_,hu he.le⟩
  by_contra! h
  have hk' := (signedSupport_nonpos_iff hn hk).mp (h.le.trans (neg_nonpos.mpr hb.le))
  linarith only [hl x hk',he,h,ht'.1,hA]

end Crossing.Contact
end
