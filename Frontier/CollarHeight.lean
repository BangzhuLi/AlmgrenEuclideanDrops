module

public import Frontier.CollarRadius
public import Frontier.LevelDomain

@[expose] public section

/-! Control of the regularised height by a supporting slab of the
limiting body. The constants use only a uniform chord bound. -/
open Set Filter Metric MeasureTheory LiMath.Analysis
open scoped Topology NNReal ENNReal
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian Crossing.Alex
variable {n : ℕ} {K E : Set (Model.X n)} {u p T S V q : Model.X n → Model.X n}
  {φ Φ ψ β J g : Model.X n → ℝ} {H U : Model.X n → Model.X n →L[ℝ] Model.X n}
  {B R L : ℝ≥0} {C M r b a δ c : ℝ} {x y z e : Model.X n}
  {D Q : Model.X n →L[ℝ] Model.X n}


theorem collar_height_support (hk : Model.body K) (hc : 0 < c)
    (hch : ∀ y ∈ K, c * ‖y-z‖^2 ≤ inner ℝ e (z-y))
    (hx : x ∈ K) (δ : ℝ) :
    height (envelope K) δ x ^ 2 ≤ δ^2 + inner ℝ e (z-x) / c := by
  let m := ‖z‖^2/2 - inner ℝ e z / (2*c)
  let v := (2*c)⁻¹ • e - z
  let f := fun y => m + inner ℝ v y
  have hf : ConvexOn ℝ K f := by
    refine ⟨hk.2.1,?_⟩
    intro y hy w hw α β hα hβ hsum
    simp only [f,inner_add_right,real_inner_smul_right,smul_eq_mul]
    linarith only [congrArg (fun t => t*m) hsum]
  have hid (y : Model.X n) :
      2*f y + ‖y‖ ^ 2 = ‖y-z‖^2 - inner ℝ e (z-y)/c := by
    rw [norm_sub_sq_real,real_inner_comm z y,inner_sub_right]
    unfold f m v
    rw [inner_sub_left,real_inner_smul_left]
    field_simp
    ring
  have ho (y) (hy : y ∈ K) : f y ≤ -(‖y‖^2)/2 := by
    have h : ‖y-z‖^2 ≤ inner ℝ e (z-y)/c := (le_div_iff₀ hc).mpr (by rw [mul_comm]; exact hch y hy)
    linarith only [hid y,show ‖y-z‖^2 ≤ inner ℝ e (z-y)/c from h]
  have h := envelope_greatest hk.1 hf ho hx
  rw [height,Real.sq_sqrt (by nlinarith [envelope_le hk.1 x hx])]
  linarith only [h,hid x,sq_nonneg ‖x-z‖]

theorem collar_height_outer {F : Set (Model.X n)} {τ η : ℝ}
    (hn : 1 ≤ n) (hf : Model.body F) (hk : Model.body K)
    (hc : 0 < c)
    (hch : ∀ p w, Outer K p w → ∀ y ∈ K, c * ‖y-p‖^2 ≤ inner ℝ w (p-y))
    (hhi : K ⊆ {y | signedSupport F y ≤ η})
    (hx : x ∈ K) (hτ : -τ ≤ signedSupport F x) (δ : ℝ) :
    height (envelope K) δ x ^ 2 ≤ δ^2 + (η + τ)/c := by
  obtain ⟨v,hv⟩ := signedSupport_max hn hf x
  obtain ⟨z,hz,-,hmax⟩ := bodySupport_max hk v
  have hout : Outer K z v := by
    refine ⟨hz,hv.1,fun y hy => ?_⟩
    rw [inner_sub_right]
    exact sub_nonpos.mpr (hmax y hy)
  refine (collar_height_support hk hc (hch z v hout) hx δ).trans
    (add_le_add_right (div_le_div_of_nonneg_right ?_ hc.le) _)
  linarith only [signedSupport_lower hf hv z,hτ,show signedSupport F z ≤ η from hhi hz]

end Crossing.Contact
end
