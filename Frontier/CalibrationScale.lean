module

public import Frontier.TiltPerimeter

@[expose] public section

/-! The error is relative to the unknown moving perimeter itself.
Solve the two inequalities before taking limits. No uniform perimeter
bound and no a priori continuity of perimeter are required. -/
open Set Filter MeasureTheory Metric LiMath.Analysis
open scoped Topology ContDiff NNReal ENNReal
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K : Set (Model.X n)} {p q u x y : Model.X n} {r t a b : ℝ}

variable {D A B : Set (Model.X n)} {d ψ f : Model.X n → ℝ} {W V : Model.X n → Model.X n}
variable {σ : Measure (Model.X n)} {c : ℝ}
open scoped Pointwise

theorem perimeter_squeeze {P I J δ : ℝ → ℝ} {P₀ b : ℝ}
    (h : Tendsto (fun t => (I t - J t) / t) (𝓝[>] (0:ℝ)) (𝓝 b))
    (hd : Tendsto (fun t => (δ t)^2 / t) (𝓝[>] (0:ℝ)) (𝓝 0))
    (he : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 ≤ P t - I t ∧
      P t - I t ≤ (δ t)^2 * P t ∧ 0 ≤ P₀ - J t ∧ P₀ - J t ≤ (δ t)^2 * P₀) :
    Tendsto (fun t => (P t - P₀) / t) (𝓝[>] (0:ℝ)) (𝓝 b) := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hd' : Tendsto (fun t => (δ t)^2) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have hf := hd.mul ht
    rw [mul_zero] at hf
    apply hf.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht'
    exact div_mul_cancel₀ _ (show 0 < t from ht').ne'
  have hlo := h.sub (hd.mul_const P₀)
  have hhi := (h.add (hd.mul_const P₀)).div ((tendsto_const_nhds (x := (1:ℝ))).sub hd')
    (by norm_num)
  rw [zero_mul,sub_zero] at hlo
  rw [zero_mul,add_zero,sub_zero,div_one] at hhi
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [he,self_mem_nhdsWithin] with t e ht'
    have ht0 : 0 < t := ht'
    rw [div_mul_eq_mul_div,← sub_div]
    exact div_le_div_of_nonneg_right (by linarith only [e.1,e.2.2.2]) ht0.le
  · filter_upwards [he,self_mem_nhdsWithin,hd'.eventually (gt_mem_nhds zero_lt_one)]
      with t e ht' hd1
    have ht0 : 0 < t := ht'
    change (P t - P₀) / t ≤ ((I t - J t) / t + δ t ^ 2 / t * P₀) / (1 - δ t ^ 2)
    rw [le_div_iff₀ (sub_pos.mpr hd1),div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div]
    exact div_le_div_of_nonneg_right (by linarith only [e.2.1,e.2.2.1]) ht0.le

theorem exists_calibration_scale :
    ∃ h : ℝ → ℝ, Tendsto h (𝓝[>] (0:ℝ)) (𝓝[>] (0:ℝ)) ∧
      Tendsto (fun t => t / h t) (𝓝[>] (0:ℝ)) (𝓝 0) ∧
      ∀ C B : ℝ, Tendsto (fun t => (C*t + B*h t)^2 / t) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  let u := fun t => Real.sqrt (Real.sqrt t)
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hu : Tendsto u (𝓝[>] 0) (𝓝 0) := by
    simpa only [Real.sqrt_zero] using ht.sqrt.sqrt
  have hu4 (t : ℝ) (hp : 0 < t) : u t ^ 4 = t := by
    rw [show 4 = 2*2 from rfl,pow_mul]
    dsimp only [u]
    rw [Real.sq_sqrt (Real.sqrt_nonneg _),Real.sq_sqrt hp.le]
  have hpos (t : ℝ) (hp : 0 < t) : 0 < u t := by unfold u; positivity
  refine ⟨fun t => u t ^ 3,?_,?_,?_⟩
  · refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using hu.pow 3
    · filter_upwards [self_mem_nhdsWithin] with t ht'
      exact pow_pos (hpos t ht') 3
  · apply hu.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht'
    rw [eq_div_iff (pow_pos (hpos t ht') 3).ne']
    exact (show u t * u t ^ 3 = u t ^ 4 by ring).trans (hu4 t ht')
  · intro C B
    have hx := (hu.pow 2).mul (((hu.const_mul C).add_const B).pow 2)
    simp only [zero_pow (by decide : 2 ≠ 0),zero_mul] at hx
    apply hx.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht'
    have ht0 : 0 < t := ht'
    rw [eq_div_iff ht0.ne']
    exact (show ∀ z t : ℝ, z^4 = t → z^2 * (C*z+B)^2 * t = (C*t+B*z^3)^2 by
      rintro z _ rfl; ring) _ _ (hu4 t ht0)

end Crossing.Contact
end
