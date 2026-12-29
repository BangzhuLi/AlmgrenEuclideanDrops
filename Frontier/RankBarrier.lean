module

public import Frontier.RankAxis

@[expose] public section

/-! Pointwise mean estimate for an arbitrary admissible radial kernel.
The cost in the small ball does not depend on its radius. -/
open Set Filter Metric MeasureTheory MeasureTheory.Measure LiMath.Analysis
open scoped Topology ContDiff NNReal ENNReal
noncomputable section
namespace Crossing.Contact

variable {T : Type*} [NormedAddCommGroup T] [InnerProductSpace ℝ T] [FiniteDimensional ℝ T]
  {V : T → ℝ} {F : T → T} {A : T → T →L[ℝ] T} {x : T}
  {φ q : ℝ → ℝ} {R ε l B L M : ℝ}


def rankMeanCost (d : ℕ) (M B L : ℝ) := 16 * (L + B + (d:ℝ)*(1+M)) + 1

theorem rank_inner_cost {t a b l e : ℝ} {d : ℕ}
    (ht : 0 < t) (ht' : t ≤ 1) (hε : 0 < ε) (hε' : ε ≤ 1)
    (hL : 0 ≤ L) (hB : 0 ≤ B) (hM : 0 ≤ M)
    (he : 0 ≤ e) (hb : 0 ≤ b)
    (ha' : a ≤ 1/ε^d) (hb' : b ≤ 1/ε^d) (hl : l ≤ 0) :
    16 * (L*a + B*t*b + (d:ℝ)*(1+M*t)*b + t*l*e) + 1 ≤
      rankMeanCost d M B L * (1/ε^d) := by
  have h₁ := mul_le_mul_of_nonneg_left ha' hL
  have h₂ := mul_le_mul (mul_le_of_le_one_right hB ht') hb' hb hB
  have h₃ := mul_le_mul (mul_le_mul_of_nonneg_left
    (add_le_add (le_refl (1:ℝ)) (mul_le_of_le_one_right hM ht')) (Nat.cast_nonneg (α := ℝ) d))
    hb' hb (by positivity)
  have h₄ := mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos ht.le hl) he
  have h₅ : 1 ≤ 1/ε^d := (one_le_div (by positivity)).mpr (pow_le_one₀ hε.le hε')
  unfold rankMeanCost
  linarith only [h₁,h₂,h₃,h₄,h₅]

theorem rank_outer_cost {t a b l e : ℝ} {d : ℕ}
    (hL : 0 ≤ L) (hB : 0 ≤ B) (hM : 0 ≤ M)
    (hR : R*(2*(d:ℝ)*M+B+L) ≤ 1/16)
    (he : (1:ℝ)/8 ≤ e) (he' : 1-M*t ≤ e) (hb : 0 ≤ b)
    (ha : a ≤ t*b) (hl : 1 ≤ -t*l-(d:ℝ)*b) (hl' : t*b ≤ R*(-t*l-(d:ℝ)*b)) :
    16 * (L*a + B*t*b + (d:ℝ)*(1+M*t)*b + t*l*e) + 1 ≤ 0 := by
  let S := -t*l-(d:ℝ)*b
  have hs : 0 ≤ S := zero_le_one.trans hl
  have h₁ := mul_le_mul_of_nonneg_left ha hL
  have h₂ := mul_le_mul_of_nonneg_left he hs
  have h₃ := mul_le_mul_of_nonneg_left he' (mul_nonneg (Nat.cast_nonneg (α := ℝ) d) hb)
  have h₄ := mul_le_mul_of_nonneg_left hl' (show 0 ≤ 2*(d:ℝ)*M+B+L by positivity)
  have h₅ := mul_le_mul_of_nonneg_right hR hs
  unfold S at h₂ h₅
  linarith only [h₁,h₂,h₃,h₄,h₅,hl]

theorem rankFlux_barrier
    (hK : RankKernel (Module.finrank ℝ T) R ε φ q)
    (hε : 0 < ε) (hε' : ε < R) (hR : R ≤ 1)
    (hsmall : R*(2*(Module.finrank ℝ T:ℝ)*M+B+L) ≤ 1/16)
    (hL : 0 ≤ L) (hB : 0 ≤ B) (hM : 0 ≤ M)
    (hx : 0 < ‖x‖) (hx' : ‖x‖ < R) (hne : ‖x‖ ≠ ε)
    (hV : DifferentiableAt ℝ V x) (hF : DifferentiableAt ℝ F x) (hA : DifferentiableAt ℝ A x)
    (hs : ∀ v w, inner ℝ (A x v) w = inner ℝ v (A x w))
    (hu : ∀ w, inner ℝ (A x w) w ≤ ‖w‖^2) (hd : ‖fderiv ℝ A x‖ ≤ M)
    (hclose : ‖A x - ContinuousLinearMap.id ℝ T‖ ≤ M * ‖x‖)
    (hl : (1:ℝ)/8 * ‖x‖^2 ≤ inner ℝ (A x x) x)
    (hv : 0 ≤ V x) (hf : traceDiv F x ≤ L * V x)
    (hb : ‖F x - A x (gradient V x)‖ ≤ B * V x) :
    16 * traceDiv (rankFlux A V F φ q) x + V x ≤
      (rankMeanCost (Module.finrank ℝ T) M B L * (1/ε^(Module.finrank ℝ T))) *
      (ball 0 ε).indicator V x := by
  obtain ⟨hφ,hq⟩ := hK.nonneg _ hx.le
  obtain ⟨he,he'⟩ := rank_axis_coeff hx hclose hl
  have aux (l : ℝ) (hdq : HasDerivAt q l ‖x‖) :=
    rankFlux_trace_bound hx (hK.diff _ hx hx') hdq hφ hq hV hF hA hs hu hd hv hf hb
  rcases lt_or_gt_of_ne hne with h|h
  · obtain ⟨ha,hb',l,hdq,hneg⟩ := hK.small _ hx h
    rw [indicator_of_mem (by simpa only [mem_ball,dist_zero_right] using h : x ∈ ball 0 ε)]
    have hcost := rank_inner_cost hx (hx'.le.trans hR) hε (hε'.le.trans hR) hL hB hM
      ((by norm_num : (0:ℝ) ≤ 1/8).trans he) hq ha hb' hneg
    linarith only [aux l hdq,mul_le_mul_of_nonneg_right hcost hv]
  obtain ⟨ha,l,hdq,h₁,h₂⟩ := hK.large _ h hx'
  rw [indicator_of_notMem (by simpa only [mem_ball,dist_zero_right,not_lt] using h.le :
    x ∉ ball 0 ε),mul_zero]
  have hcost := rank_outer_cost hL hB hM hsmall he he' hq ha h₁ h₂
  linarith only [aux l hdq,mul_le_mul_of_nonneg_right hcost hv]

end Crossing.Contact
end
