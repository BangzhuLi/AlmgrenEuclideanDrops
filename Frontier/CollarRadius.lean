module

public import Frontier.HeavyContact
public import Frontier.SlopeSupport
public import Frontier.SlopeRegular
public import Frontier.UniformSlope

@[expose] public section

/-! A bound for s W(p) uniform in the smoothing parameter, and the
two-point inverse estimate at the local scale s(x). -/
open Set Filter Metric MeasureTheory LiMath.Analysis
open scoped Topology NNReal ENNReal
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian Crossing.Alex
variable {n : ℕ} {K E : Set (Model.X n)} {u p T S V q : Model.X n → Model.X n}
  {φ Φ ψ β J g : Model.X n → ℝ} {H U : Model.X n → Model.X n →L[ℝ] Model.X n}
  {B R L : ℝ≥0} {C M r b a δ c : ℝ} {x y z e : Model.X n}
  {D Q : Model.X n →L[ℝ] Model.X n}

theorem collar_W_one (z : Model.X n) : 1 ≤ W z := by
  nlinarith only [W_pos z,W_sq z,sq_nonneg ‖z‖]

theorem collar_W_norm (z : Model.X n) : ‖z‖ ≤ W z := by
  nlinarith only [W_pos z,W_sq z]

theorem collar_W_lip (n : ℕ) : LipschitzWith 1 (W (X := Model.X n)) := by
  refine lipschitzWith_of_nnnorm_fderiv_le (𝕜 := ℝ)
    (fun v => (W_gradient v).differentiableAt) ?_
  intro v
  change ‖fderiv ℝ W v‖ ≤ (1:ℝ)
  rw [(W_gradient v).hasFDerivAt.fderiv]
  simpa using (norm_normal_lt_one v).le

theorem collar_scale (hn : 1 ≤ n) (hk : Model.body K) (hu : Supports (envelope K) u K)
    (hc : 0 < c)
    (hch : ∀ p w, Outer K p w → ∀ y ∈ K, c * ‖y-p‖^2 ≤ inner ℝ w (p-y))
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hx : x ∈ interior K) :
    height (envelope K) δ x * W (slope (envelope K) u δ x) ≤ W (1/(2*c)) := by
  let s := height (envelope K) δ x
  let p := slope (envelope K) u δ x
  have hs : 0 < s := envelope_height_positive hk hδ (interior_subset hx)
  have hsp : s • p = x + u x := smul_inv_smul₀ hs.ne' _
  let : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have hr := envelope_radius_le hk.1 hk.2.1 hx (hu _ (interior_subset hx)) hc hch
  have hr' : 0 ≤ radius (envelope K) (fun _ => u x) x := Real.sqrt_nonneg _
  have hh : s^2 = -2 * envelope K x - ‖x‖^2 + δ^2 :=
    Real.sq_sqrt (by nlinarith [envelope_le hk.1 x (interior_subset hx)])
  have hp : s * ‖p‖ = ‖x + u x‖ := by
    rw [← hsp,norm_smul,Real.norm_of_nonneg hs.le]
  change s * W p ≤ _
  apply le_of_sq_le_sq _ (W_pos _).le
  have hsq := pow_le_pow_left₀ hr' hr 2
  rw [radius_sq (envelope_le hk.1 _ (interior_subset hx))] at hsq
  rw [mul_pow,W_sq,W_sq,mul_add,mul_one,← mul_pow,hp,Real.norm_eq_abs,sq_abs]
  nlinarith only [hsq,hh,pow_le_pow_left₀ hδ.le hδ' 2]

theorem collar_secant (hk : Model.body K) (hu : Supports (envelope K) u K)
    (hδ : 0 < δ) (hx : x ∈ K) (hy : y ∈ K) :
    let s := height (envelope K) δ
    let p := slope (envelope K) u δ
    inner ℝ (p x) (y-x) + (s x)⁻¹ / 2 * ‖y-x‖^2 ≤ s x - s y := by
  intro s p
  have hs : 0 < s x := envelope_height_positive hk hδ hx
  have hsq (v) (hv : v ∈ K) : (s v)^2 = -2 * envelope K v - ‖v‖^2 + δ^2 :=
    Real.sq_sqrt (by nlinarith [envelope_le hk.1 v hv])
  have hid : ‖y‖ ^ 2 = ‖x‖ ^ 2 + 2 * inner ℝ x (y - x) + ‖y - x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq y, ← real_inner_self_eq_norm_sq x,
      ← real_inner_self_eq_norm_sq (y - x), inner_sub_left, inner_sub_right,
      inner_sub_right, real_inner_comm y x]
    ring
  have hp : s x * inner ℝ (p x) (y - x) =
      inner ℝ x (y - x) + inner ℝ (u x) (y - x) := by
    have h : s x • p x = x + u x := smul_inv_smul₀ hs.ne' _
    rw [← real_inner_smul_left,h,inner_add_left]
  apply (mul_le_mul_iff_right₀ hs).mp
  have hc := congrArg (fun t : ℝ => t * ‖y-x‖^2) (mul_inv_cancel₀ hs.ne')
  linarith only [hu x hx y hy,hid,hp,hc,hsq x hx,hsq y hy,sq_nonneg (s x - s y)]

theorem collar_two_point (hk : Model.body K) (hu : Supports (envelope K) u K)
    (hδ : 0 < δ) (hx : x ∈ K) (hy : y ∈ K) :
    let s := height (envelope K) δ
    let p := slope (envelope K) u δ
    dist x y ≤ 2 * s x * dist (p x) (p y) := by
  intro s p
  have hs : 0 < s x := envelope_height_positive hk hδ hx
  have hs' : 0 < s y := envelope_height_positive hk hδ hy
  have hh := collar_secant hk hu hδ hx hy
  have hi := collar_secant hk hu hδ hy hx
  change inner ℝ (p x) (y-x) + (s x)⁻¹ / 2 * ‖y-x‖^2 ≤ s x - s y at hh
  change inner ℝ (p y) (x-y) + (s y)⁻¹ / 2 * ‖x-y‖^2 ≤ s y - s x at hi
  rw [← neg_sub x y,inner_neg_right,norm_neg] at hh
  have h : (s x)⁻¹ / 2 * ‖x-y‖^2 ≤ inner ℝ (p x - p y) (x-y) := by
    rw [inner_sub_left]
    linarith only [hh,hi,mul_nonneg (inv_pos.mpr hs').le (sq_nonneg ‖x-y‖)]
  rw [dist_eq_norm,dist_eq_norm]
  by_cases hxy : x = y
  · simp [hxy]
  have h' := h.trans (real_inner_le_norm _ _)
  rw [sq,← mul_assoc,mul_le_mul_iff_left₀ (norm_sub_pos_iff.mpr hxy),
    div_mul_eq_mul_div,div_le_iff₀ (by norm_num : (0:ℝ) < 2),inv_mul_le_iff₀ hs] at h'
  exact h'.trans_eq (by ring)

end Crossing.Contact
end
