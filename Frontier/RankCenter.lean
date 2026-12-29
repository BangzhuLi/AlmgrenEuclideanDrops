module

public import Frontier.RankScale

@[expose] public section

/-! Project the endpoints of an arbitrary chord onto the tangent plane at
a nearest boundary point to its midpoint. These projections are opposite,
even when neither endpoint lies on that plane. -/
open Set Filter Metric MeasureTheory MeasureTheory.Measure LiMath.Analysis
open scoped Topology ContDiff NNReal ENNReal
noncomputable section
namespace Crossing.Contact

variable {T : Type*} [NormedAddCommGroup T] [InnerProductSpace ℝ T] [FiniteDimensional ℝ T]
  {U : T → ℝ} {x y z : T} {L C : ℝ≥0} {R : ℝ}

variable {n : ℕ} {K : Set (Model.X n)} {g : Model.X n → ℝ}
  {p q x₀ y₀ u : Model.X n} {r M c : ℝ} {a b : tangentSpace u}


theorem rank_center_pair (hn : 1 ≤ n) (hk : Model.body K) (ho : Outer K p u)
    {y : Model.X n} (hy : y ∈ K) :
    ∃ (q w : Model.X n) (b : tangentSpace w) (s t : ℝ), Outer K q w ∧
      0 ≤ s ∧ 0 ≤ t ∧ s+t ≤ inner ℝ u (p-y) ∧
      p = q + (b : Model.X n) - s • w ∧ y = q - (b : Model.X n) - t • w ∧
      ‖y-p‖^2 = 4*‖b‖^2 + (s-t)^2 := by
  let m := (1/2:ℝ) • p + (1/2:ℝ) • y
  obtain ⟨w,hw⟩ := signedSupport_max hn hk m
  let d := signedSupport K m
  let q := m - d • w
  have hq : Outer K q w := signedMax_outer hk hw
  let s := inner ℝ w (q-p)
  let t := inner ℝ w (q-y)
  have hs : 0 ≤ s := by unfold s; rw [← neg_sub,inner_neg_right]; exact neg_nonneg.mpr (hq.2.2 p ho.1)
  have ht : 0 ≤ t := by unfold t; rw [← neg_sub,inner_neg_right]; exact neg_nonneg.mpr (hq.2.2 y hy)
  have hst : s+t = -(2*d) := by
    unfold s t
    rw [← inner_add_right,show q-p+(q-y) = -(2*d) • w by unfold q m; module,
      real_inner_smul_right,real_inner_self_eq_norm_sq,hw.1]
    ring
  have hu := le_signedSupport hk ho.2.1 m
  rw [bodySupport_outer hk ho] at hu
  have hle : s+t ≤ inner ℝ u (p-y) := by
    change inner ℝ u ((1/2:ℝ) • p + (1/2:ℝ) • y) - inner ℝ u p ≤ d at hu
    rw [inner_add_right,real_inner_smul_right,real_inner_smul_right] at hu
    rw [inner_sub_right]
    linarith only [hst,hu]
  let b : tangentSpace w := ⟨p-q+s • w,by
    change inner ℝ w (p-q+s • w) = 0
    rw [inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hw.1,
      ← neg_sub q p,inner_neg_right]
    unfold s
    ring⟩
  have hp : p = q + (b : Model.X n) - s • w := by
    change p = q + (p-q+s • w) - s • w
    abel
  have hy' : y = q - (b : Model.X n) - t • w := by
    change y = q - (p-q+s • w) - t • w
    rw [show q - (p-q+s • w) - t • w = q - (p-q) - (s+t) • w by rw [add_smul]; abel,hst]
    unfold q m
    module
  have he : y-p = (-2:ℝ) • (b : Model.X n) + (s-t) • w := by
    conv_lhs => rw [hy',hp]
    module
  refine ⟨q,w,b,s,t,hq,hs,ht,hle,hp,hy',?_⟩
  rw [he,norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,real_inner_comm,
    show inner ℝ w (b : Model.X n) = 0 from b.2,norm_smul,norm_smul,
    mul_pow,mul_pow,Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs,hw.1]
  change (-2:ℝ)^2 * ‖b‖^2 + 2 * (-2 * ((s-t) * 0)) + (s-t)^2 * 1^2 = _
  ring

theorem rank_center_bound (ho : Outer K p u)
    {y : Model.X n} (hy : y ∈ K)
    {s t k : ℝ}
    (hp : p + (a : Model.X n) - s • u ∈ K)
    (hy' : y = p - (a : Model.X n) - t • u)
    (hz : tangentHeight K p u 0 = 0)
    (hb : k * ‖a‖^2 ≤ rankDiff (tangentHeight K p u) a 0) :
    k * ‖a‖^2 ≤ s+t := by
  have h₁ := rank_fibre_le ho hp
  have h₂ := rank_fibre_le ho (a := -a) (s := t) (by
    rw [Submodule.coe_neg,← sub_eq_add_neg,← hy']; exact hy)
  rw [rankDiff,zero_add,zero_sub,hz,add_zero,sub_zero] at hb
  exact hb.trans (add_le_add h₁ h₂)

end Crossing.Contact
end
