module

public import Frontier.ExteriorLayer
public import Frontier.DistanceGradient
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.BumpFunction.Basic

@[expose] public section

open Set Filter Metric MeasureTheory 
open scoped Topology ContDiff NNReal ENNReal Interval
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K : Set (Model.X n)} {r A B L : ℝ}

/-- A cutoff on the physical space, before any choice of transport or
extension to slope space. The two bounds can be chosen from the radius
alone and do not depend on the translation. -/
structure LayerCutoff (K : Set (Model.X n)) (t : Model.X n) (A B : ℝ) where
  τ : Model.X n → ℝ
  cover : ∀ y, (outerHeight K t y)^2 ≤ (τ y)^2
  smooth : ContDiff ℝ 1 τ
  bound : ∀ y, |τ y| ≤ A
  grad : ∀ y, ‖fderiv ℝ τ y‖ ≤ A
  clip : ∀ x y, |τ y - τ x| ≤ B * min 1 ‖y-x‖
  grad_clip : ∀ x y, ‖fderiv ℝ τ y - fderiv ℝ τ x‖ ≤ B * min 1 ‖y-x‖
  inside : ∀ x ∈ K, τ (x+t) ≤ 0
  zero : ∀ x ∈ frontier K, τ (x+t) = 0
  mono : ∀ x ∈ K, ∀ y ∈ K, τ (x+t) - τ (y+t) ≤ max 0 (signedSupport K x - signedSupport K y)

private structure LayerProfile (r A L : ℝ) where
  q : ℝ → ℝ
  b : ℝ → ℝ
  hd : ∀ x, HasDerivAt q (b x) x
  base : q 0 = 0
  bound : ∀ x, |q x| ≤ A
  cover : ∀ x, (min 1 (max 0 x))^2 ≤ (q x)^2
  mono : ∀ x y, q x - q y ≤ max 0 (x-y)
  stop : ∀ x, x ≤ -(r/4) → q x = q (-(r/4))
  flat : ∀ x, x ≤ -(r/4) → b x = 0
  unit : ∀ x, |b x| ≤ 1
  lip : ∀ x y, |b x - b y| ≤ L * |x-y|

private theorem layer_profile (hr : 0 < r) :
    ∃ A L : ℝ, 1 ≤ A ∧ 0 ≤ L ∧ Nonempty (LayerProfile r A L) := by
  let b : ContDiffBump (1/2 : ℝ) := ⟨1/2,1/2+r/4,by norm_num,by linarith⟩
  let q (s : ℝ) := ∫ z in (0:ℝ)..s, b z
  have hc : ContDiff ℝ 1 b := b.contDiff
  obtain ⟨L,hL⟩ := (b.hasCompactSupport.fderiv ℝ).exists_bound_of_continuous
    (hc.continuous_fderiv one_ne_zero)
  have hi : Integrable b volume := b.continuous.integrable_of_hasCompactSupport b.hasCompactSupport
  have h0 : q 0 = 0 := by simp [q]
  have hunit (x : ℝ) : |b x| ≤ 1 := by
    rw [abs_of_nonneg b.nonneg]
    exact b.le_one
  have hflat (x : ℝ) (hx : x ≤ -(r/4)) : b x = 0 := by
    apply b.zero_of_le_dist
    rw [Real.dist_eq]
    change 1/2 + r/4 ≤ _
    linarith only [hx,neg_le_abs (x-1/2)]
  have hd (x : ℝ) : HasDerivAt q (b x) x :=
    intervalIntegral.integral_hasDerivAt_right (b.continuous.intervalIntegrable _ _)
      (b.continuous.stronglyMeasurableAtFilter volume _) b.continuous.continuousAt
  have hdiff (x y : ℝ) : q x - q y = ∫ z in y..x, b z := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ => hd z)
      (b.continuous.intervalIntegrable _ _)]
  have hmono : Monotone q := by
    intro x y h
    rw [← sub_nonneg,hdiff]
    exact intervalIntegral.integral_nonneg_of_forall h (fun _ => b.nonneg)
  have heq (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) : q x = x := by
    have hb : EqOn (b : ℝ → ℝ) (fun _ => (1:ℝ)) (uIcc 0 x) := by
      intro z hz
      apply b.one_of_mem_closedBall
      rw [mem_closedBall,Real.dist_eq]
      rw [uIcc_of_le hx] at hz
      change |z - 1/2| ≤ 1/2
      rw [abs_le]
      constructor <;> linarith only [hz.1,hz.2,hx']
    unfold q
    rw [intervalIntegral.integral_congr hb,intervalIntegral.integral_const,smul_eq_mul]
    ring
  refine ⟨max 1 (∫ z, ‖b z‖),|L|,le_max_left _ _,abs_nonneg _,⟨⟨q,b,hd,h0,?_,?_,?_,?_,hflat,hunit,?_⟩⟩⟩
  · intro x
    rw [← Real.norm_eq_abs]
    exact intervalIntegral.norm_integral_le_integral_norm_uIoc.trans
      ((setIntegral_le_integral hi.norm (Eventually.of_forall fun z => norm_nonneg _)).trans
        (le_max_right _ _))
  · intro x
    rcases le_total x 0 with hx|hx
    · rw [max_eq_left hx,min_eq_right zero_le_one,zero_pow (by decide : (2:ℕ) ≠ 0)]
      exact sq_nonneg _
    rw [max_eq_right hx]
    rcases le_total x 1 with h|h
    · rw [min_eq_right h,heq x hx h]
    rw [min_eq_left h]
    exact pow_le_pow_left₀ zero_le_one ((heq 1 zero_le_one le_rfl).symm.trans_le (hmono h)) 2
  · intro x y
    rcases le_total x y with h|h
    · exact (sub_nonpos.mpr (hmono h)).trans (le_max_left _ _)
    rw [hdiff,max_eq_right (sub_nonneg.mpr h)]
    have he := intervalIntegral.norm_integral_le_of_norm_le_const (a := y) (b := x)
      (f := b) (C := 1) (fun z _ => by rw [Real.norm_eq_abs]; exact hunit z)
    rw [Real.norm_eq_abs,one_mul,abs_of_nonneg (sub_nonneg.mpr h)] at he
    exact (le_abs_self _).trans he
  · intro x hx
    rw [← sub_eq_zero,hdiff]
    have hz : EqOn (b : ℝ → ℝ) (fun _ => (0:ℝ)) (uIcc (-(r/4)) x) := by
      rw [uIcc_comm,uIcc_of_le hx]
      exact fun z h => hflat z h.2
    rw [intervalIntegral.integral_congr hz,intervalIntegral.integral_zero]
  · intro x y
    rw [← Real.norm_eq_abs,← Real.norm_eq_abs (x-y)]
    exact (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hc.differentiable one_ne_zero z)
      (fun z _ => (hL z).trans (le_abs_self _)) (mem_univ y) (mem_univ x)

private theorem layer_profile_field (hn : 1 ≤ n) (hk : Model.body K)
    (hr : 0 < r) (hroll : InnerSpheres K r) (hL : 0 ≤ L) (P : LayerProfile r A L)
    (t : Model.X n) :
    let τ := fun y => P.q (signedSupport K (y-t))
    ContDiff ℝ 1 τ ∧ (∀ y, ‖fderiv ℝ τ y‖ ≤ 1) ∧
      ∀ x y, ‖fderiv ℝ τ y - fderiv ℝ τ x‖ ≤ (L + 2/r) * ‖y-x‖ := by
  let d := fun y => signedSupport K (y-t)
  let τ := fun y => P.q (d y)
  choose ν hν using signedSupport_max hn hk
  let V := fun y => P.b (d y) • ν (y-t)
  have hd : Continuous d := (continuous_signedSupport hn hk).comp
    (continuous_id.sub continuous_const)
  have hdif (x : Model.X n) : HasFDerivAt τ ((InnerProductSpace.toDual ℝ (Model.X n)) (V x)) x := by
    by_cases hx : -(r/2) < d x
    · have ho : IsOpen {y | -(r/2) < signedSupport K y} :=
        isOpen_lt continuous_const (continuous_signedSupport hn hk)
      have hg := ((signed_collar hn hk hr hroll).1.differentiableOn one_ne_zero
        (x-t) hx).differentiableAt (ho.mem_nhds hx) |>.hasGradientAt
      rw [signedMax_gradient hn hk hr hroll hx (hν (x-t))] at hg
      have hdx : HasFDerivAt d ((InnerProductSpace.toDual ℝ (Model.X n)) (ν (x-t))) x := by
        have hshift : HasFDerivAt (fun y => y-t) (ContinuousLinearMap.id ℝ (Model.X n)) x :=
          (hasFDerivAt_id x).sub_const t
        exact (hasGradientAt_iff_hasFDerivAt.mp hg).comp x hshift
      unfold V
      rw [map_smul]
      exact (P.hd (d x)).comp_hasFDerivAt x hdx
    · have hl : d x < -(r/4) := by linarith only [hr,not_lt.mp hx]
      unfold V
      rw [P.flat _ hl.le,zero_smul,map_zero]
      apply (hasFDerivAt_const (P.q (-(r/4))) x (𝕜 := ℝ)).congr_of_eventuallyEq
      filter_upwards [hd.continuousAt.eventually (gt_mem_nhds hl)] with z hz
      exact P.stop _ hz.le
  have hV (x : Model.X n) : ‖V x‖ = |P.b (d x)| := by
    unfold V
    rw [norm_smul,(hν _).1,mul_one,Real.norm_eq_abs]
  have hflip (x y : Model.X n) : ‖fderiv ℝ τ y - fderiv ℝ τ x‖ ≤ (L+2/r)*‖y-x‖ := by
    rw [(hdif y).fderiv,(hdif x).fderiv,← map_sub,LinearIsometryEquiv.norm_map]
    have hd' : |d y - d x| ≤ ‖y-x‖ := by
      have h := lipschitzWith_iff_norm_sub_le.mp (signedSupport_lipschitz hn hk) (y-t) (x-t)
      rw [NNReal.coe_one,one_mul,sub_sub_sub_cancel_right,Real.norm_eq_abs] at h
      exact h
    have hχ := (P.lip (d y) (d x)).trans (mul_le_mul_of_nonneg_left hd' hL)
    have hi : L * ‖y-x‖ ≤ (L+2/r) * ‖y-x‖ :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (norm_nonneg _)
    by_cases hx : P.b (d x) = 0
    · rw [show V x = 0 by simp [V,hx],sub_zero,hV]
      rw [hx,sub_zero] at hχ
      exact hχ.trans hi
    by_cases hy : P.b (d y) = 0
    · rw [show V y = 0 by simp [V,hy],zero_sub,norm_neg,hV]
      rw [hy,zero_sub,abs_neg] at hχ
      exact hχ.trans hi
    have hl (z : Model.X n) (hz : P.b (d z) ≠ 0) : -(r/2) < d z := by
      have hb := lt_of_not_ge (fun h => hz (P.flat _ h))
      linarith only [hr,hb]
    have hn' : ‖ν (y-t) - ν (x-t)‖ ≤ 2/r * ‖y-x‖ := by
      have h := signedMax_lipschitz hk hr hroll (hν (y-t)) (hν (x-t)) (hl y hy) (hl x hx)
      rw [sub_sub_sub_cancel_right] at h
      rw [div_mul_eq_mul_div,le_div_iff₀ hr]
      linarith only [h]
    unfold V
    refine (norm_sub_le_norm_sub_add_norm_sub _ (P.b (d x) • ν (y-t)) _).trans ?_
    rw [← sub_smul,← smul_sub,norm_smul,norm_smul,(hν _).1,mul_one,Real.norm_eq_abs,
      Real.norm_eq_abs,add_mul]
    exact add_le_add hχ ((mul_le_of_le_one_left (norm_nonneg _) (P.unit _)).trans hn')
  have hC : 0 ≤ L+2/r := by positivity
  have hlip : LipschitzWith (Real.toNNReal (L+2/r)) (fderiv ℝ τ) := by
    rw [lipschitzWith_iff_norm_sub_le,Real.coe_toNNReal _ hC]
    exact fun x y => hflip y x
  refine ⟨contDiff_one_iff_fderiv.mpr ⟨fun x => (hdif x).differentiableAt,hlip.continuous⟩,
    ?_,hflip⟩
  intro y
  change ‖fderiv ℝ τ y‖ ≤ 1
  rw [(hdif y).fderiv,LinearIsometryEquiv.norm_map,hV]
  exact P.unit _

private theorem clipped_pair_bound {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    {f : X → Y} (hb : ∀ x, ‖f x‖ ≤ A)
    (hl : ∀ x y, ‖f y - f x‖ ≤ L * ‖y - x‖)
    (hA : 2*A ≤ B) (hL : L ≤ B) (x y : X) :
    ‖f y - f x‖ ≤ B * min 1 ‖y-x‖ := by
  rcases le_total 1 ‖y-x‖ with h|h
  · rw [min_eq_left h,mul_one]
    exact (norm_sub_le _ _).trans (by linarith only [hb x,hb y,hA])
  rw [min_eq_right h]
  exact (hl x y).trans (mul_le_mul_of_nonneg_right hL (norm_nonneg _))

theorem exists_layerCutoff (hn : 1 ≤ n) (hr : 0 < r) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ K : Set (Model.X n), Model.body K → InnerSpheres K r →
      ∀ t, Nonempty (LayerCutoff K t A B) := by
  obtain ⟨A,L,hA,hL,⟨P⟩⟩ := layer_profile hr
  let B := 2*A + 1 + (L+2/r)
  have hc : 0 ≤ L+2/r := by positivity
  have hA₀ : 0 < A := one_pos.trans_le hA
  have hA' : 2*A ≤ B := by unfold B; linarith only [hc]
  have hB : 1 ≤ B := by unfold B; linarith only [hc,hA]
  have hB' : L+2/r ≤ B := by unfold B; linarith only [hA]
  refine ⟨A,B,hA₀,one_pos.trans_le hB,?_⟩
  intro K hk hroll t
  let τ := fun y => P.q (signedSupport K (y-t))
  obtain ⟨hs,hg,hl⟩ := layer_profile_field hn hk hr hroll hL P t
  have hb (x) : ‖τ x‖ ≤ A := by rw [Real.norm_eq_abs]; exact P.bound _
  have h1 (x y) : ‖τ y - τ x‖ ≤ 1 * ‖y-x‖ :=
    (convex_univ : Convex ℝ (univ : Set (Model.X n))).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hs.differentiable one_ne_zero z) (fun z _ => hg z) (mem_univ x) (mem_univ y)
  have he (x) : τ (x+t) = P.q (signedSupport K x) := by unfold τ; rw [add_sub_cancel_right]
  refine ⟨⟨τ,fun y => P.cover _,hs,fun y => P.bound _,fun y => (hg y).trans hA,?_,
    clipped_pair_bound (fun y => (hg y).trans hA) hl hA' hB',?_,?_,?_⟩⟩
  · intro x y
    rw [← Real.norm_eq_abs]
    exact clipped_pair_bound hb h1 hA' hB x y
  · intro x hx
    rw [he]
    have h := P.mono (signedSupport K x) 0
    rw [P.base,sub_zero,sub_zero,max_eq_left ((signedSupport_nonpos_iff hn hk).mpr hx)] at h
    exact h
  · intro x hx
    rw [he,signedSupport_frontier hn hk hx,P.base]
  · intro x _ y _
    rw [he,he]
    exact P.mono _ _

end Crossing.Contact
end
