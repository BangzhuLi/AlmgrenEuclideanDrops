module

public import Frontier.FibreLevel

@[expose] public section

/-! Slopes of the fibre defining function. -/
open Set Filter Metric
open scoped Topology ContDiff
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K : Set (Model.X n)} {p q u x y : Model.X n} {r t : ℝ}

private theorem normalized_slope_dist {a b : ℝ} {w z : Model.X n}
    (hu : ‖u‖ = 1) (ha : 1/2 ≤ a) (hz : ‖z‖ ≤ 2)
    (hx : a = inner ℝ (a • w) u) (hy : b = inner ℝ (b • z) u) :
    ‖w-z‖ ≤ 6 * ‖a • w - b • z‖ := by
  have hab : |b-a| ≤ ‖a • w - b • z‖ := by
    rw [abs_sub_comm,show a-b = inner ℝ (a • w - b • z) u by rw [inner_sub_left,← hx,← hy]]
    simpa only [hu,mul_one] using abs_real_inner_le_norm (a • w-b • z) u
  have he : a • (w-z) = (a • w - b • z) + (b-a) • z := by
    rw [smul_sub,sub_smul]
    abel
  have hl : (1/2) * ‖w-z‖ ≤ ‖a • w - b • z‖ + ‖a • w - b • z‖ * 2 := by
    calc
      _ ≤ a * ‖w-z‖ := mul_le_mul_of_nonneg_right ha (norm_nonneg _)
      _ = ‖a • (w-z)‖ := by rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by linarith : 0 < a)]
      _ ≤ _ := by
        rw [he]
        refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
        rw [norm_smul,Real.norm_eq_abs]
        exact mul_le_mul hab hz (norm_nonneg _) (norm_nonneg _)
  linarith only [hl]

theorem fibre_slopes (hk : Model.body K) (h : InnerSpheres K r) (hp : Outer K p u)
    (hr : 0 < r) :
    ∃ V : Model.X n → Model.X n,
    (∀ x ∈ ball p (r/4), inner ℝ (V x) u = 1 ∧ ‖V x‖ ≤ 2 ∧
      Outer K (x - fibreLevel K u x • u) (‖V x‖⁻¹ • V x)) ∧
    (∀ x ∈ ball p (r/4), ∀ y ∈ ball p (r/4),
      inner ℝ (V x) (y-x) ≤ fibreLevel K u y - fibreLevel K u x) ∧
    (∀ x ∈ ball p (r/4), ∀ y ∈ ball p (r/4),
      |fibreLevel K u y - fibreLevel K u x| ≤ 2 * ‖y-x‖) ∧
    ∀ x ∈ ball p (r/4), ∀ y ∈ ball p (r/4), ‖V x - V y‖ ≤ (18/r)*‖x-y‖ := by
  obtain ⟨N,hN,hu,hLip⟩ := inner_spheres_normal hk h hr
  let D := ball p (r/4)
  let f := fibreLevel K u
  let q := fun x => x - f x • u
  let a := fun x => inner ℝ (N (q x)) u
  let V := fun x => (a x)⁻¹ • N (q x)
  have top (x) (hx : x ∈ D) : q x ∈ frontier K := (fibre_top hk h hp hr hx).2
  have pos (x) (hx : x ∈ D) : 1/2 ≤ a x := by
    have hq : ‖q x - p‖ < r/2 := by
      have hf := (fibre_top hk h hp hr hx).1
      change |f x| < _ at hf
      change dist x p < _ at hx
      rw [dist_eq_norm] at hx
      rw [show q x - p = (x-p) - f x • u by unfold q; abel]
      refine lt_of_le_of_lt (norm_sub_le _ _) ?_
      rw [norm_smul,hp.2.1,mul_one,Real.norm_eq_abs]
      linarith
    have hl := hLip (q x) (top x hx) p (outer_on_frontier hp)
    rw [← hu p u hp,norm_sub_rev] at hl
    have he := real_inner_le_norm (u-N (q x)) u
    rw [inner_sub_left,real_inner_self_eq_norm_sq,hp.2.1,mul_one] at he
    have hb : ‖u-N (q x)‖ ≤ 1/2 := by
      apply le_of_mul_le_mul_left _ hr
      exact hl.trans (by linarith)
    unfold a
    linarith
  have rel (x) (hx : x ∈ D) : a x • V x = N (q x) := by
    exact smul_inv_smul₀ (by linarith only [pos x hx] : a x ≠ 0) _
  have normV (x) (hx : x ∈ D) : ‖V x‖ = (a x)⁻¹ := by
    unfold V
    rw [norm_smul,(hN _ (top x hx)).2.1,mul_one,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (by linarith only [pos x hx]))]
  have small (x) (hx : x ∈ D) : ‖V x‖ ≤ 2 := by
    rw [normV x hx,inv_le_iff_one_le_mul₀ (by linarith only [pos x hx])]
    linarith only [pos x hx]
  have support (x) (hx : x ∈ D) (y) (hy : y ∈ D) :
      inner ℝ (V x) (y-x) ≤ f y - f x := by
    have ht := (hN _ (top x hx)).2.2 _ (hN _ (top y hy)).1
    rw [show q y - q x = (y-x) - (f y - f x) • u by unfold q; rw [sub_smul]; abel,
      inner_sub_right,real_inner_smul_right] at ht
    unfold V
    rw [real_inner_smul_left,inv_mul_le_iff₀ (by linarith only [pos x hx])]
    unfold a
    linarith only [ht]
  have bound (x) (hx : x ∈ D) (y) (hy : y ∈ D) : f x - f y ≤ 2 * ‖y-x‖ := by
    have ht := support x hx y hy
    have he := (real_inner_le_norm (V x) (x-y)).trans
      (mul_le_mul_of_nonneg_right (small x hx) (norm_nonneg _))
    rw [norm_sub_rev,← neg_sub y x,inner_neg_right] at he
    linarith only [he,ht]
  have lip (x) (hx : x ∈ D) (y) (hy : y ∈ D) : |f y - f x| ≤ 2 * ‖y-x‖ := by
    rw [abs_le]
    exact ⟨by linarith only [bound x hx y hy],by rw [norm_sub_rev]; exact bound y hy x hx⟩
  refine ⟨V,?_,support,lip,?_⟩
  · intro x hx
    refine ⟨?_,small x hx,?_⟩
    · change inner ℝ ((a x)⁻¹ • N (q x)) u = _
      rw [real_inner_smul_left]
      exact inv_mul_cancel₀ (by linarith only [pos x hx] : a x ≠ 0)
    · rw [normV x hx,inv_inv,rel x hx]
      exact hN _ (top x hx)
  · intro x hx y hy
    have hi := normalized_slope_dist (w := V x) (b := a y) hp.2.1 (pos x hx) (small y hy)
      (by rw [rel x hx]) (by rw [rel y hy])
    rw [rel x hx,rel y hy] at hi
    have hb := hLip _ (top x hx) _ (top y hy)
    have hc : ‖q x - q y‖ ≤ 3 * ‖x-y‖ := by
      rw [show q x - q y = (x-y) - (f x - f y) • u by unfold q; rw [sub_smul]; abel]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul,hp.2.1,mul_one,Real.norm_eq_abs]
      linarith only [lip y hy x hx]
    rw [div_mul_eq_mul_div,le_div_iff₀ hr]
    linarith only [mul_le_mul_of_nonneg_left hi hr.le,hb,hc]

end Crossing.Contact
end
