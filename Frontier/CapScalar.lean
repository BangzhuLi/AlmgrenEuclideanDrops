module

public import Frontier.RollingBall

@[expose] public section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal Pointwise
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K E F : Set (Model.X n)} {g : Model.X n → ℝ} {a v w r R m : ℝ}

/-- The only scalar comparison required after transferring the cap tests.
The factor 1 / sqrt ((C+1)^2 * (C+1+2*N)) bounds the half-width divided by t from below.
The final statement uses the half-width l and the depth t². -/
theorem halfwidth_of_loss {N C t l : ℝ} (hN : 0 ≤ N) (hC : 0 ≤ C)
    (ht : 0 < t) (ht' : t ≤ 1) (hl : 0 ≤ l)
    (h : let α := C+1
         let B := α + 2*N
         let D := 1 + α^2*l^2/2 + t^2/(4*B)
         α / D - 1/4 - (2*N/t^2)*(1-1/D) ≤ C) :
    2 / Real.sqrt ((C+1)^2 * (C+1+2*N)) * t ≤ 2*l := by
  let α := C+1
  let B := α + 2*N
  let D := 1 + α^2*l^2/2 + t^2/(4*B)
  have hα : 0 < α := by unfold α; positivity
  have hB : 0 < B := by unfold B; positivity
  have hD : 0 < D := by unfold D; positivity
  have hD' : 0 ≤ D - 1 := by
    have : 0 ≤ α^2*l^2/2 + t^2/(4*B) := by positivity
    unfold D
    linarith
  change α / D - 1/4 - (2*N/t^2)*(1-1/D) ≤ C at h
  have h' := mul_le_mul_of_nonneg_left h hD.le
  rw [mul_sub,mul_sub,mul_div_cancel₀ _ hD.ne',mul_left_comm D,mul_sub,
    mul_one,mul_div_cancel₀ _ hD.ne'] at h'
  have hx : 3/4 ≤ (C+1/4+2*N/t^2)*(D-1) := by
    have he : α = C+1 := rfl
    rw [he] at h'
    linarith only [h']
  have hsmall : t^2 ≤ 1 := by nlinarith only [ht,ht']
  have ht2 := sq_pos_of_pos ht
  have hmax : C+1/4+2*N/t^2 ≤ B/t^2 := by
    rw [le_div_iff₀ ht2,add_mul,div_mul_cancel₀ _ ht2.ne']
    unfold B α
    linarith only [mul_le_mul_of_nonneg_left hsmall (by positivity : 0 ≤ C+1/4)]
  have ha := hx.trans (mul_le_mul_of_nonneg_right hmax hD')
  rw [div_mul_eq_mul_div,le_div_iff₀ ht2] at ha
  have hd : D-1 = α^2*l^2/2 + t^2/(4*B) := by unfold D; ring
  rw [hd, mul_add, show B * (t^2/(4*B)) = t^2/4 by field_simp] at ha
  have hh : t^2 ≤ α^2*B*l^2 := by linarith only [ha]
  have hs : 0 < Real.sqrt (α^2*B) := by positivity
  change 2 / Real.sqrt (α^2 * B) * t ≤ 2*l
  rw [div_mul_eq_mul_div,div_le_iff₀ hs]
  have hs' : t ≤ Real.sqrt (α^2*B)*l := by
    apply le_of_sq_le_sq _ (by positivity)
    rwa [mul_pow, Real.sq_sqrt (by positivity)]
  linarith only [hs']

end Crossing.Contact
end
