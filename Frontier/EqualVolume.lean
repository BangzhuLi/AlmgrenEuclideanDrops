module

public import Frontier.LevelSelect
public import Frontier.LevelShape

@[expose] public section

/-! An approximate boundary law for a true smooth positive-curvature body. -/
open Set Filter MeasureTheory Metric LiMath.Analysis
open MeasureTheory.Measure
open scoped Topology ContDiff NNReal ENNReal Pointwise
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K : Set (Model.X n)} {p u x : Model.X n} {r t b : ℝ}
variable {g : Model.X n → ℝ} {v a : ℝ}

/-- A single compact convex set at *exactly* the original volume.
The auxiliary potential c - H realizes the genuine boundary curvature and
is not asserted to be convex. The last bound always concerns the original g. -/
theorem convex_min_approx_stationary (hn : 1 ≤ n) (hv : 0 < v)
    (hg : Model.potential g) (hm : Model.convexMin g v K)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (S : Set (Model.X n)) (H : Model.X n → ℝ),
      Model.body S ∧ volume S = volume K ∧
      {x | signedSupport K x ≤ -ε} ⊆ S ∧ S ⊆ {x | signedSupport K x ≤ ε} ∧
      ContDiff ℝ 2 H ∧ (∀ c : ℝ, Model.stationary (fun x => c - H x) S c) ∧
      ∀ x ∈ frontier S, |H x + g x - surfacePressure K g| ≤ ε := by
  obtain ⟨r,M,δ,k,hr,hM,hδ,_,hk,hsub,hpos,hint,_,hq⟩ :=
    convex_min_smooth_levels hn hv hg hm
  obtain ⟨p,s,hs,hball⟩ := signed_inner_ball hn hm.1
  have hp : signedSupport K p ≤ -s := hball (mem_closedBall_self hs.le)
  obtain ⟨T,hT⟩ := hm.1.1.exists_bound_of_continuousOn
    (continuous_id (X := Model.X n)).continuousOn
  let B := 2+T^2/2
  have hB : 0 < B := by unfold B; positivity
  obtain ⟨h,hh,hsmall⟩ := exists_between
    (show 0 < min δ (min (min s (min (r/8) ε) / B) (ε / (M * (B+1)))) by positivity)
  obtain ⟨hl,hu⟩ := lt_min_iff.mp hsmall
  obtain ⟨hb,hc⟩ := lt_min_iff.mp hu
  rw [lt_div_iff₀ hB,mul_comm h] at hb
  rw [lt_div_iff₀ (by positivity),mul_comm h] at hc
  obtain ⟨hb₁,hb₂⟩ := lt_min_iff.mp hb
  obtain ⟨hb₃,hb₄⟩ := lt_min_iff.mp hb₂
  obtain ⟨hf,hess,hd,he⟩ := hq h hh hl
  have hcv := tubeLevel_convex hn hm.1 hk hsub hpos hint hh
  obtain ⟨t,_,hbody,hvol,hlo,hhi,hsurf⟩ := select_convex_tube
    (p := p) (b := B*h) hn hm.1 hT hh le_rfl (by linarith only [hp,hb₁]) hf.continuous hcv hd
  let S := {x | tubeLevel K k h x ≤ t}
  have hne : ∀ x ∈ frontier S, gradient (tubeLevel K k h) x ≠ 0 := by
    intro x hx
    have hlow := (he x ((hsurf x hx).trans_lt hb₃)).1
    exact norm_pos_iff.mp (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) hlow)
  obtain ⟨H,hH,hval,hgeom⟩ := level_shape_smooth_curvature hbody rfl hf hne hh
    (fun x _ => hess x)
  refine ⟨S,H,hbody,hvol,?_,?_,hH,hgeom,?_⟩
  · intro x hx
    exact hlo (le_trans hx (neg_le_neg hb₄.le))
  · intro x hx
    exact le_trans (hhi hx) hb₄.le
  intro x hx
  rw [hval hx]
  refine (he x ((hsurf x hx).trans_lt hb₃)).2.trans ?_
  have hm' := mul_le_mul_of_nonneg_left (hsurf x hx) hM.le
  linarith only [hc,hm']

end Crossing.Contact
end
