module

public import Frontier.GraphJet
public import Frontier.GraphColumn

@[expose] public section

/-! Differentiating a nondivergence equation by a finite difference.
No second derivative of the unknown is assumed. -/
open Set Metric MeasureTheory LiMath.Analysis
open scoped Topology NNReal ContDiff
noncomputable section
namespace Crossing.Contact

section Scale
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] {D : Set X}
  {V : X → Y} {z x e : X} {M t : ℝ}

theorem graphDQ_center (h : GraphJet V D M) (hM : 0 ≤ M) (he : ‖e‖ ≤ 1)
    (ht : 0 < t) (ht1 : t ≤ 1) (hi : closedBall x (3*t^4) ⊆ D)
    (hz : z ∈ closedBall x (2*t^4)) :
    ‖graphDQ V e t z - fderiv ℝ V x e‖ ≤ 2 * M * t^3 := by
  have hk := graphDQ_local ht ht1 hi hz
  have h₁ := graphDQ_approx h hM he ht ht1 hk
  have hz₁ := hk (mem_closedBall_self (by positivity))
  have hx := hi (mem_closedBall_self (by positivity))
  have h₂ := h.mod4 _ hx _ hz₁ t ht ht1 (by
    rw [← dist_eq_norm]
    exact (mem_closedBall.mp hz).trans (by nlinarith [show 0 ≤ t^4 by positivity]))
  refine (norm_sub_le_norm_sub_add_norm_sub _ (fderiv ℝ V z e) _).trans ?_
  rw [show 2 * M * t^3 = M * t^3 + M * t^3 by ring]
  apply add_le_add
  · exact h₁.trans (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one ht.le ht1 (by decide)) hM)
  · exact ((fderiv ℝ V z - fderiv ℝ V x).le_opNorm e).trans
      ((mul_le_of_le_one_right (norm_nonneg _) he).trans h₂)

set_option maxHeartbeats 350000 in
theorem graphDQ_pair {A : X → Y →L[ℝ] ℝ} (hA : GraphJet A D M)
    (hM : 0 ≤ M) (he : ‖e‖ ≤ 1) (ht : 0 < t) (ht1 : t ≤ 1)
    (hi : closedBall x (3*t^4) ⊆ D) (hz : z ∈ closedBall x (2*t^4))
    {u v w : Y} (hu : ‖u‖ ≤ M) (hvu : ‖u-v‖ ≤ M*t^3) (hw : ‖w‖ ≤ M/t) :
    ‖graphDQ A e t z u - fderiv ℝ A x e u‖ ≤ 2*M*t^3*M ∧
    ‖fderiv ℝ A x e u - fderiv ℝ A x e v‖ ≤ M*(M*t^3) ∧
    ‖(A x-A z) w‖ ≤ 2*M^2*t^3 := by
  have hx := hi (mem_closedBall_self (by positivity))
  have h₂ : ‖(graphDQ A e t z - fderiv ℝ A x e) u‖ ≤ 2*M*t^3*M :=
    ((graphDQ A e t z - fderiv ℝ A x e).le_opNorm u).trans
      (mul_le_mul (graphDQ_center hA hM he ht ht1 hi hz) hu (norm_nonneg _) (by positivity))
  have h₃ : ‖fderiv ℝ A x e (u-v)‖ ≤ M*(M*t^3) :=
    ((fderiv ℝ A x e).le_opNorm _).trans
      (mul_le_mul (((fderiv ℝ A x).le_opNorm e).trans
        ((mul_le_of_le_one_right (norm_nonneg _) he).trans (hA.bound _ hx)))
        hvu (norm_nonneg _) hM)
  rw [map_sub] at h₃
  refine ⟨h₂, h₃, ?_⟩
  have hb : ‖A x-A z‖ ≤ M*(2*t^4) := by
    have hsub : closedBall x (2*t^4) ⊆ D :=
      (closedBall_subset_closedBall (by gcongr; norm_num : 2*t^4 ≤ 3*t^4)).trans hi
    refine ((convex_closedBall _ _).norm_image_sub_le_of_norm_fderiv_le
      (fun y hy => hA.diff y (hsub hy)) (fun y hy => hA.bound y (hsub hy))
      hz (mem_closedBall_self (by positivity))).trans ?_
    rw [norm_sub_rev,← dist_eq_norm]
    exact mul_le_mul_of_nonneg_left (mem_closedBall.mp hz) hM
  have h₄' : M*(2*t^4)*(M/t) = 2*M^2*t^3 := by field_simp
  exact ((A x-A z).le_opNorm _).trans
    ((mul_le_mul hb hw (norm_nonneg _) (by positivity)).trans_eq h₄')

end Scale

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  {D : Set X} {z x e : X} {M t : ℝ} {V : X → X} {f : X → ℝ}
  {A : X → ((X →L[ℝ] X) →L[ℝ] ℝ)}

theorem graphDQ_eq (hV : GraphJet V D M)
    (heq : ∀ y ∈ D, A y (fderiv ℝ V y) = f y) (hz : z ∈ D) (hs : z + t^8 • e ∈ D) :
    A x (fderiv ℝ (graphDQ V e t) z) =
      graphDQ f e t z - graphDQ A e t z (fderiv ℝ V (z+t^8 • e)) +
      (A x - A z) (fderiv ℝ (graphDQ V e t) z) := by
  rw [(graphDQ_hasFDerivAt hV hz hs).fderiv]
  unfold graphDQ
  simp only [map_smul,map_sub,sub_apply,smul_apply,
    heq _ hs,heq _ hz,smul_eq_mul]
  ring

private theorem combineDQ {a b c d f g j M t : ℝ}
    (h₁ : ‖a-b‖ ≤ 2*M*t^3) (h₂ : ‖c-d‖ ≤ 2*M*t^3*M)
    (h₃ : ‖d-f‖ ≤ M*(M*t^3)) (h₄ : ‖g‖ ≤ 2*M^2*t^3)
    (hj : j = a-c+g) :
    |j - (b-f)| ≤ (2*M+5*M^2)*t^3 := by
  simp only [Real.norm_eq_abs,abs_le] at *
  constructor
  · linarith only [hj,h₁.1,h₂.2,h₃.2,h₄.1]
  · linarith only [hj,h₁.2,h₂.1,h₃.1,h₄.2]

theorem graphDQ_error (hV : GraphJet V D M) (hA : GraphJet A D M)
    (hf : GraphJet f D M) (hM : 0 ≤ M) (he : ‖e‖ ≤ 1)
    (heq : ∀ y ∈ D, A y (fderiv ℝ V y) = f y)
    (ht : 0 < t) (ht1 : t ≤ 1) (hi : closedBall x (3*t^4) ⊆ D)
    (hz : z ∈ closedBall x (2*t^4)) :
    |A x (fderiv ℝ (graphDQ V e t) z) - linearGraphRhs A V f e x| ≤
      (2*M + 5*M^2) * t^3 := by
  have hk := graphDQ_local ht ht1 hi hz
  have hs' := graphDQ_shift he t z
  have hs := hk hs'
  have hz₁ := hk (mem_closedBall_self (by positivity))
  have hx := hi (mem_closedBall_self (by positivity))
  have hr : ‖z + t^8 • e - x‖ ≤ 3*t^4 := by
    have hp : t^8 ≤ t^4 := pow_le_pow_of_le_one ht.le ht1 (by decide)
    rw [← dist_eq_norm]
    rw [mem_closedBall] at hs' hz
    exact (dist_triangle _ z _).trans (by linarith only [hz,hs',hp])
  have h₁ := graphDQ_center hf hM he ht ht1 hi hz
  obtain ⟨h₂,h₃,h₄⟩ := graphDQ_pair hA hM he ht ht1 hi hz (hV.bound _ hs)
    (hV.mod4 _ hx _ hs t ht ht1 hr) (graphDQ_deriv_bound hV he ht ht1 hk)
  exact combineDQ h₁ h₂ h₃ h₄ (graphDQ_eq hV heq hz₁ hs)

end Crossing.Contact
end
