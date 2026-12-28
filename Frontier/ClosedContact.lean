import Frontier.InteriorUpper
import Frontier.RadiusTrace

/-! The actual contact radius and its normalized field extend on the closed body.
No regularized slope appears in the Lipschitz constant. -/
open Set Filter MeasureTheory MeasureTheory.Measure Metric
open scoped Topology NNReal
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian LiMath.Analysis
variable {n : ℕ} {K : Set (Model.X n)} {u : Model.X n → Model.X n} {L : ℝ≥0}
    {x y : Model.X n} {F : Model.X n → ℝ}

private theorem contact_radius_sub_le (hu : Supports F u K)
    (hm : ∀ z ∈ K, F z ≤ -(‖z‖^2)/2)
    (hx : x ∈ K) (hy : y ∈ K) (hR : 0 < radius F u x) :
    radius F u x - radius F u y ≤ ‖u x-u y‖ := by
  have h : radius F u x ^ 2 - radius F u y ^ 2 ≤ ‖x + u x‖^2 - ‖x + u y‖^2 := by
    have hi := hu y hy x hx
    rw [inner_sub_right] at hi
    rw [radius_sq (u := u) (hm x hx), radius_sq (u := u) (hm y hy),
        norm_add_sq_real y, norm_add_sq_real x (u y), real_inner_comm (u y) y,
        real_inner_comm (u y) x]
    linarith only [hi]
  have hy' : 0 ≤ radius F u y := Real.sqrt_nonneg _
  apply (mul_le_mul_iff_left₀ (add_pos_of_pos_of_nonneg hR hy')).mp
  calc
    _ = radius F u x ^ 2 - radius F u y ^ 2 := by ring
    _ ≤ ‖x + u x‖^2 - ‖x + u y‖^2 := h
    _ = (‖x + u x‖ - ‖x + u y‖) * (‖x + u x‖ + ‖x + u y‖) := by ring
    _ ≤ ‖u x - u y‖ * (radius F u x + radius F u y) := by
      have hu' := norm_sub_norm_le (x + u x) (x + u y)
      rw [add_sub_add_left_eq_sub] at hu'
      exact mul_le_mul hu' (add_le_add (enclosed hm (hu x hx) hx x hx)
        (enclosed hm (hu y hy) hy x hx)) (by positivity) (by positivity)

theorem contact_radius_lipschitz (hu : Supports F u K)
    (hm : ∀ z ∈ K, F z ≤ -(‖z‖^2)/2) (hl : LipschitzOnWith L u K)
    (hR : ∀ z ∈ K, 0 < radius F u z) :
    LipschitzOnWith L (radius F u) K := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  refine le_trans ?_ (hl.dist_le_mul _ hx _ hy)
  rw [Real.dist_eq,dist_eq_norm]
  refine abs_sub_le_iff.mpr ⟨contact_radius_sub_le hu hm hx hy (hR x hx),?_⟩
  rw [norm_sub_rev]
  exact contact_radius_sub_le hu hm hy hx (hR y hy)

def closedContactNormal (F : Model.X n → ℝ) (u : Model.X n → Model.X n) (x : Model.X n) :=
  (radius F u x)⁻¹ • (x + u x)

theorem closed_contact_normal_lip (hu : Supports F u K)
    (hm : ∀ z ∈ K, F z ≤ -(‖z‖^2)/2) (hl : LipschitzOnWith L u K)
    {m : ℝ} (hpos : 0 < m) (hR : ∀ z ∈ K, m ≤ radius F u z) :
    LipschitzOnWith (Real.toNNReal ((1+2*(L:ℝ))/m)) (closedContactNormal F u) K := by
  let Z := closedContactNormal F u
  let R := radius F u
  have hr (x) (hx : x ∈ K) : 0 < R x := hpos.trans_le (hR x hx)
  have hR' : LipschitzOnWith L R K := contact_radius_lipschitz hu hm hl hr
  have hzx (x) (hx : x ∈ K) : R x • Z x = x + u x := smul_inv_smul₀ (hr _ hx).ne' _
  have hb (x) (hx : x ∈ K) : ‖Z x‖ ≤ 1 := by
    change ‖(R x)⁻¹ • (x+u x)‖ ≤ 1
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (hr x hx).le),
      inv_mul_le_iff₀ (hr x hx),mul_one]
    exact enclosed hm (hu _ hx) hx _ hx
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  apply le_trans _ (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _) dist_nonneg)
  rw [div_mul_eq_mul_div,le_div_iff₀ hpos,mul_comm]
  have he : R x • (Z x-Z y) = (x-y)+(u x-u y)+(R y-R x) • Z y := by
    rw [smul_sub,sub_smul,hzx x hx,hzx y hy]
    abel
  calc
    m * dist (Z x) (Z y) ≤ R x * dist (Z x) (Z y) :=
      mul_le_mul_of_nonneg_right (hR x hx) dist_nonneg
    _ = ‖R x • (Z x-Z y)‖ := by rw [norm_smul,Real.norm_of_nonneg (hr x hx).le,dist_eq_norm]
    _ ≤ ‖x-y‖ + ‖u x-u y‖ + ‖(R y-R x) • Z y‖ := by
      rw [he]
      exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ dist x y + (L:ℝ)*dist x y + ((L:ℝ)*dist x y)*1 := by
      rw [norm_smul,← dist_eq_norm,← dist_eq_norm,← dist_eq_norm,dist_comm (R y)]
      exact add_le_add (add_le_add le_rfl (hl.dist_le_mul _ hx _ hy))
        (mul_le_mul (hR'.dist_le_mul _ hx _ hy) (hb y hy) (norm_nonneg _) (by positivity))
    _ = _ := by ring

end Crossing.Contact
end
