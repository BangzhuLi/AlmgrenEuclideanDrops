module

public import Frontier.LevelApprox

@[expose] public section

/-! Approximation of finite convex potentials on one fixed ball.
No global Lipschitz bound or restriction on the growth at infinity is used. -/
open Set Filter MeasureTheory Metric
open scoped ContDiff
noncomputable section
namespace Crossing.Contact

variable {n : ℕ} {p g : Model.X n → ℝ} {h B ε : ℝ}

/-- Convexity of the convolution only requires continuity and convexity of
the input, even when the average is not normalized. -/
theorem potentialMoll_convex (hg : ConvexOn ℝ univ g)
    (hp : Continuous p) (hs : HasCompactSupport p) (hpos : ∀ z, 0 ≤ p z) (h : ℝ) :
    ConvexOn ℝ univ (potentialMoll volume p g h) := by
  let F : Model.X n → Model.X n → ℝ := fun x z => p z * g (x - h • z)
  have hint (x : Model.X n) : Integrable (F x) volume :=
    (hp.mul (hg.locallyLipschitz.continuous.comp
      (continuous_const.sub (continuous_id.const_smul h)))).integrable_of_hasCompactSupport
        hs.mul_right
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  change (∫ z, F (a • x + b • y) z) ≤ a * (∫ z, F x z) + b * (∫ z, F y z)
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add ((hint x).const_mul a) ((hint y).const_mul b)]
  apply integral_mono (hint _) (((hint x).const_mul a).add ((hint y).const_mul b))
  intro z
  have hu := hg.2 (mem_univ (x - h • z)) (mem_univ (y - h • z)) ha hb hab
  rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hab, one_smul,
    smul_eq_mul, smul_eq_mul] at hu
  dsimp only [F, Pi.add_apply]
  rw [mul_left_comm a, mul_left_comm b, ← mul_add]
  exact mul_le_mul_of_nonneg_left hu (hpos z)

/-- The even probability kernel gives a global majorant, by pairing the two
opposite displacements. Neither compactness of the domain nor a bound on
the derivative of the potential is assumed. -/
theorem le_potentialMoll_even (hg : ConvexOn ℝ univ g)
    (hp : Continuous p) (hs : HasCompactSupport p)
    (hpos : ∀ z, 0 ≤ p z) (hm : (∫ z, p z) = 1) (he : ∀ z, p (-z) = p z)
    (h : ℝ) (x : Model.X n) : g x ≤ potentialMoll volume p g h x := by
  let F := fun z => p z * g (x - h • z)
  let H := fun z => p z * g (x + h • z)
  have hi : Integrable p volume := hp.integrable_of_hasCompactSupport hs
  have hc := hg.locallyLipschitz.continuous
  have hf : Integrable F volume :=
    (hp.mul (hc.comp (continuous_const.sub (continuous_id.const_smul h)))).integrable_of_hasCompactSupport
      hs.mul_right
  have hh : Integrable H volume :=
    (hp.mul (hc.comp (continuous_const.add (continuous_id.const_smul h)))).integrable_of_hasCompactSupport
      hs.mul_right
  have heq : (∫ z, H z) = ∫ z, F z := by
    rw [← integral_neg_eq_self F volume]
    simp only [F,H,he,smul_neg,sub_neg_eq_add]
  have hmono : (fun z => p z * g x) ≤ (fun z => (1/2 : ℝ)*F z + (1/2 : ℝ)*H z) := by
    intro z
    have h0 : (0 : ℝ) ≤ 1/2 := by norm_num
    have h1 : (1/2 : ℝ) + 1/2 = 1 := by norm_num
    have hav := hg.2 (mem_univ (x - h • z)) (mem_univ (x + h • z)) h0 h0 h1
    have mid : (1/2 : ℝ) • (x - h • z) + (1/2 : ℝ) • (x + h • z) = x := by
      rw [← smul_add,show x - h • z + (x + h • z) = x + x by abel,
        smul_add, ← add_smul, h1,one_smul]
    rw [mid,smul_eq_mul,smul_eq_mul] at hav
    dsimp only [F,H]
    rw [mul_left_comm (1/2 : ℝ) (p z),mul_left_comm (1/2 : ℝ) (p z),← mul_add]
    exact mul_le_mul_of_nonneg_left hav (hpos z)
  have hm' := integral_mono (hi.mul_const (g x))
    ((hf.const_mul (1/2 : ℝ)).add (hh.const_mul (1/2 : ℝ))) hmono
  dsimp only [Pi.add_apply] at hm'
  rw [integral_mul_const,hm,one_mul,integral_add (hf.const_mul _) (hh.const_mul _),
    integral_const_mul,integral_const_mul,heq] at hm'
  change g x ≤ ∫ z, F z
  linarith only [hm']

/-- One scale bound works for the entire ball and for every normalized
nonnegative unit kernel. -/
theorem potentialMoll_uniform_ball (hg : Continuous g) (B : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ h : ℝ, 0 < h → h < δ →
      ∀ p : Model.X n → ℝ, Continuous p → Function.support p ⊆ ball 0 1 →
        (∀ z, 0 ≤ p z) → (∫ z, p z) = 1 →
        ∀ x ∈ closedBall (0 : Model.X n) B, |potentialMoll volume p g h x - g x| ≤ ε := by
  have hu := (isCompact_closedBall (0 : Model.X n) (B + 1)).uniformContinuousOn_of_continuous
    hg.continuousOn
  obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuousOn_iff.mp hu ε hε
  refine ⟨min 1 δ,lt_min one_pos hδ,?_⟩
  intro h hh hmin p hp hs hpos hm x hx
  have hc : HasCompactSupport p := HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall 0 1) (hs.trans ball_subset_closedBall)
  have hF := hg.comp (continuous_const (y := x) |>.sub (continuous_id.const_smul h))
  have hi := (hp.smul hF).integrable_of_hasCompactSupport (μ := volume) hc.smul_right
  rw [← Real.norm_eq_abs]
  apply kernel_mean_error (F := fun z => g (x - h • z))
    (hp.integrable_of_hasCompactSupport hc) hpos hm hi
  filter_upwards with z hz
  obtain ⟨h1,h2⟩ := lt_min_iff.mp hmin
  have hz' : ‖z‖ < 1 := by simpa using hs hz
  have hsmall : ‖h • z‖ ≤ h := by
    rw [norm_smul_of_nonneg hh.le]
    exact mul_le_of_le_one_right hh.le hz'.le
  have hx' : ‖x‖ ≤ B := by simpa using hx
  have hxy : x - h • z ∈ closedBall (0 : Model.X n) (B + 1) := by
    rw [mem_closedBall,dist_zero_right]
    exact (norm_sub_le _ _).trans (add_le_add hx' (hsmall.trans h1.le))
  have hx0 : x ∈ closedBall (0 : Model.X n) (B + 1) :=
    closedBall_subset_closedBall (le_add_of_nonneg_right zero_le_one) hx
  rw [← dist_eq_norm]
  apply le_of_lt
  apply hd _ hxy _ hx0
  rw [dist_comm,dist_eq_norm,sub_sub_cancel]
  exact hsmall.trans_lt h2

/-- Smooth convex global majorants approximate every finite convex function
uniformly on the prescribed ball. In particular no coercivity is required. -/
theorem smooth_local_convex_majorant (hg : ConvexOn ℝ univ g) (B : ℝ) (hε : 0 < ε) :
    ∃ G : Model.X n → ℝ, ContDiff ℝ ∞ G ∧ ConvexOn ℝ univ G ∧ (∀ x, g x ≤ G x) ∧
      ∀ x ∈ closedBall (0 : Model.X n) B, |G x - g x| ≤ ε := by
  obtain ⟨δ,hδ,hu⟩ := potentialMoll_uniform_ball hg.locallyLipschitz.continuous B hε
  obtain ⟨k,hk,hsub,hpos,hi,he⟩ := exists_even_smooth_unit_kernel (volume : Measure (Model.X n))
  have hc : HasCompactSupport k := HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall 0 1) (hsub.trans ball_subset_closedBall)
  have hh := half_pos hδ
  exact ⟨potentialMoll volume k g (δ / 2),
    potentialMoll_smooth hg.locallyLipschitz.continuous hk hc hh.ne',
    potentialMoll_convex hg hk.continuous hc hpos _,
    le_potentialMoll_even hg hk.continuous hc hpos hi he _,
    hu _ hh (half_lt_self hδ) k hk.continuous hsub hpos hi⟩

theorem smooth_local_potential (hg : Model.potential g) {B ε : ℝ} (hB : 0 ≤ B) (hε : 0 < ε) :
    ∃ G : Model.X n → ℝ, ContDiff ℝ 2 G ∧ ConvexOn ℝ univ G ∧
      ∀ x ∈ closedBall (0 : Model.X n) B, |G x - g x| ≤ ε := by
  obtain ⟨G, hs, hc, _, he⟩ := smooth_local_convex_majorant hg.1 |B| hε
  rw [abs_of_nonneg hB] at he
  exact ⟨G, hs.of_le (by norm_num), hc, he⟩

end Crossing.Contact
end
