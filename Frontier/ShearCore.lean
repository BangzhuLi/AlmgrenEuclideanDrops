module

public import Frontier.ShearMap
public import Frontier.SlopeTight

@[expose] public section

/-! A common homothetic core for a convex body and the inverse shear.
The part left out has volume at most linear in the shear parameter. -/
open Set Filter MeasureTheory Metric LiMath.Analysis
open scoped Topology ContDiff NNReal ENNReal Pointwise RealInnerProductSpace
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K E : Set (Model.X n)} {u v x y : Model.X n} {t a b m : ℝ}
variable {g : Model.X n → ℝ} {V : ℝ}

variable {p : Model.X n} {r R : ℝ}

theorem shear_body (hk : Model.body K) (h : inner ℝ u v = 0) (t : ℝ) :
    Model.body (shearEquiv h t '' K) := by
  let A := shearEquiv h t
  refine ⟨hk.1.image A.continuous, hk.2.1.linear_image A.toLinearEquiv.toLinearMap, ?_⟩
  exact (hk.2.2.image A).mono (interior_maximal (image_mono interior_subset)
    (A.toHomeomorph.isOpenMap _ isOpen_interior))

theorem shear_motion (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (h : inner ℝ u v = 0)
    (t : ℝ) (x : Model.X n) :
    ‖shearEquiv h t x - x‖ ≤ |t| * ‖x‖ := by
  rw [shear_apply,add_sub_cancel_left,norm_smul,hu,mul_one,Real.norm_eq_abs,abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  simpa only [hv,one_mul] using abs_real_inner_le_norm v x

theorem shear_ball (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (h : inner ℝ u v = 0)
    (ht : |t| ≤ 1) (hx : x ∈ closedBall (0 : Model.X n) R) :
    shearEquiv h t x ∈ closedBall (0 : Model.X n) (2*R) := by
  rw [mem_closedBall,dist_zero_right] at hx ⊢
  have h₁ := (shear_motion hu hv h t x).trans (mul_le_of_le_one_left (norm_nonneg _) ht)
  exact (norm_le_norm_sub_add (shearEquiv h t x) x).trans (by linarith)

theorem shear_core_margin (hc : Convex ℝ K) (hb : closedBall p r ⊆ K)
    (ha : a ∈ Ioo (0:ℝ) 1) (hx : x ∈ restoreSet K p a) {z : Model.X n}
    (hz : ‖z‖ ≤ (1-a)*r) : x + z ∈ K := by
  have hp : 0 < 1-a := sub_pos.mpr ha.2
  have h : p + (1-a)⁻¹ • z ∈ K := by
    apply hb
    rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul_of_nonneg (by positivity),
        inv_mul_le_iff₀ hp]
    exact hz
  obtain ⟨y,hy,rfl⟩ := hx
  obtain ⟨w,hw,rfl⟩ := mem_smul_set.mp hy
  simpa only [smul_add, smul_inv_smul₀ hp.ne',add_assoc] using
    hc hw h ha.1.le (sub_nonneg.mpr ha.2.le) (by ring)

theorem shear_core (hk : Model.body K) (hr : 0 < r) (hb : closedBall p r ⊆ K)
    (hR : K ⊆ closedBall 0 R) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (h : inner ℝ u v = 0)
    (ha : a ∈ Ioo (0:ℝ) 1) (ht : |t| * R ≤ (1-a)*r) :
    restoreSet K p a ⊆ K ∩ (shearEquiv h (-t) '' K) := by
  intro x hx
  have hxK : x ∈ K := by
    simpa using shear_core_margin hk.2.1 hb ha hx (z := 0)
      (by rw [norm_zero]; exact mul_nonneg (sub_nonneg.mpr ha.2.le) hr.le)
  refine ⟨hxK, shearEquiv h t x, ?_,shearLin_inv h t x⟩
  have hxb := hR hxK
  rw [mem_closedBall,dist_zero_right] at hxb
  have hz := (shear_motion hu hv h t x).trans
    ((mul_le_mul_of_nonneg_left hxb (abs_nonneg _)).trans ht)
  simpa using shear_core_margin hk.2.1 hb ha hx hz

theorem shear_shell_le (hk : Model.body K) (hr : 0 < r) (hb : closedBall p r ⊆ K)
    (ha : a ∈ Ioo (0:ℝ) 1) :
    volume.real (K \ restoreSet K p a) ≤ n * (1-a) * volume.real K := by
  rw [homothety_shell_volume hk.1 hk.2.1 hr hb ha]
  apply mul_le_mul_of_nonneg_right _ measureReal_nonneg
  have hi := one_add_mul_le_pow (a := a-1) (by linarith [ha.1]) n
  rw [show 1+(a-1)=a by ring] at hi
  linarith

end Crossing.Contact
end
