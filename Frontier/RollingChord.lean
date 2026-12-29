module

public import Frontier.CalibratedChord

@[expose] public section

/-! Transfer the one-sided upper estimate to a tilted mollification.
Only the base point must lie in the collar. The resulting rolling radius
survives exact volume selection, curvature control and transport calibration. -/
open Set Filter Metric MeasureTheory LiMath.Analysis
open scoped Topology ContDiff NNReal ENNReal Pointwise
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K S : Set (Model.X n)} {x y z p u v : Model.X n}
  {g k φ H : Model.X n → ℝ} {r R c b a s h t M ε : ℝ}


theorem tubeLevel_quadratic_upper (hn : 1 ≤ n) (hk : Model.body K)
    (hr : 0 < r) (hroll : InnerSpheres K r)
    (hp : ContDiff ℝ ∞ k) (hs : Function.support k ⊆ ball 0 1)
    (hpos : ∀ z, 0 ≤ k z) (hm : ∫ z, k z = 1) (hh : 0 < h)
    (hx : -(r/2) < signedSupport K x - h)
    (y : Model.X n) :
    tubeLevel K k h y - tubeLevel K k h x ≤
      inner ℝ (gradient (tubeLevel K k h) x) (y-x) + (1/r + h/2) * ‖y-x‖^2 := by
  obtain ⟨L,V,hV,hN⟩ := norm_extension_collar hn hk hr hroll
  have he := signed_potentialMoll_smooth hn hk hp hs hpos hm hh
  have hy := (signed_moll_collar hn hk hs hh hx).self_of_nhds
  have hc : HasCompactSupport k := HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall 0 1) (hs.trans ball_subset_closedBall)
  have hi : Integrable k volume := hp.continuous.integrable_of_hasCompactSupport hc
  let F := potentialMoll volume k (signedSupport K) h
  have hed : gradient F x = ∫ z, k z • V (x - h • z) := by
    unfold F
    rw [he.2.2.2,moll]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    dsimp only
    by_cases hz : k z = 0
    · rw [hz,zero_smul,zero_smul]
    · rw [hN _ (hy z hz)]
  have hv : Integrable (fun z => k z • V (x - h • z)) volume :=
    (hp.continuous.smul (hV.continuous.comp (continuous_const.sub
      (continuous_id.const_smul h)))).integrable_of_hasCompactSupport hc.smul_right
  have hd (w : Model.X n) : Integrable (fun z => k z * signedSupport K (w-h • z)) volume := by
    have ht := (continuous_signedSupport hn hk).comp
      (continuous_const (y := w) |>.sub (continuous_id.const_smul h))
    exact (hp.continuous.smul ht).integrable_of_hasCompactSupport hc.smul_right
  let a := ‖y-x‖^2 / r
  have h₁ : F y - F x ≤ inner ℝ (gradient F x) (y-x) + a := by
    let T := innerSL ℝ (y-x)
    rw [hed,real_inner_comm]
    change _ ≤ T (∫ z, k z • V (x - h • z)) + a
    have ha : a = ∫ z, k z * a := by rw [integral_mul_const,hm,one_mul]
    rw [← T.integral_comp_comm hv,ha,← integral_add (T.integrable_comp hv) (hi.mul_const _)]
    unfold F potentialMoll
    rw [← integral_sub (hd y) (hd x)]
    refine integral_mono ((hd y).sub (hd x)) ((T.integrable_comp hv).add (hi.mul_const _)) ?_
    intro z
    change k z * signedSupport K (y-h • z) - k z * signedSupport K (x-h • z) ≤
      T (k z • V (x-h • z)) + k z * a
    rw [map_smul,smul_eq_mul,← mul_add,← mul_sub]
    by_cases hz : k z = 0
    · simp [hz]
    rw [hN _ (hy z hz)]
    apply mul_le_mul_of_nonneg_left _ (hpos z)
    change _ ≤ inner ℝ (y-x) _ + a
    rw [real_inner_comm]
    have ht : -(r/2) < signedSupport K (x-h • z) := hy z hz
    have hg := (signed_collar hn hk hr hroll).2.1 _ ht
    have hq := signedMax_quadratic hn hk hr hroll hg (by linarith only [hr,ht]) (y-h • z)
    rw [sub_sub_sub_cancel_right] at hq
    apply sub_le_iff_le_add'.mp
    exact hq.trans (div_le_div_of_nonneg_left (sq_nonneg _) hr (by linarith only [ht]))
  have hn' : h/2 * ‖y-x‖^2 = h/2 * ‖y-x‖^2 := rfl
  conv_lhs at hn' => rw [norm_sub_sq_real,real_inner_comm x y]
  change levelTilt F h y - levelTilt F h x ≤
    inner ℝ (gradient (levelTilt F h) x) (y-x) + (1/r + h/2) * ‖y-x‖^2
  rw [levelTilt_gradient (he.1.differentiable (by norm_num)),inner_add_left,
    real_inner_smul_left,inner_sub_right x,real_inner_self_eq_norm_sq]
  unfold levelTilt
  unfold a at h₁
  rw [div_eq_mul_one_div] at h₁
  linarith only [h₁,hn']

/-- The radius is uniform for 0 < h ≤ r/4. -/
def tubeRollingRadius (r : ℝ) : ℝ := 1 / (4 * (1/r + r/8))

theorem tubeRollingRadius_pos (hr : 0 < r) : 0 < tubeRollingRadius r := by
  unfold tubeRollingRadius
  positivity

/-- The ball on the inward side lies below the tangent quadratic. -/
theorem inner_spheres_of_level_upper (hb : Model.body S) (he : S = {y | φ y ≤ t})
    (hf : ContDiff ℝ ∞ φ)
    (ha : 0 < a) (hR : 0 < R) (hprod : a * R = 1/4)
    (hgrad : ∀ x ∈ frontier S, 1/2 ≤ ‖gradient φ x‖)
    (hup : ∀ x ∈ frontier S, ∀ y, φ y - φ x ≤ inner ℝ (gradient φ x) (y-x) + a * ‖y-x‖^2) :
    InnerSpheres S R := by
  intro p u ho y hy
  have hx := outer_on_frontier ho
  have hm := hgrad p hx
  obtain ⟨hval,hv⟩ := chord_level_outer hb he hf ho
    (norm_pos_iff.mp (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) hm))
  rw [Metric.mem_closedBall,dist_eq_norm] at hy
  have hs := pow_le_pow_left₀ (norm_nonneg _) hy 2
  rw [show y - (p - R • u) = (y-p) + R • u by abel,norm_add_sq_real,norm_smul,
    Real.norm_of_nonneg hR.le,ho.2.1,mul_one,real_inner_smul_right,
    real_inner_comm u (y-p)] at hs
  have hsign : inner ℝ u (y-p) ≤ 0 := by
    apply nonpos_of_mul_nonpos_right _ hR
    linarith only [hs,sq_nonneg ‖y-p‖]
  have hq := hup p hx y
  rw [hval] at hq
  conv_rhs at hq => lhs; rw [hv,real_inner_smul_left]
  have hcancel : a * R * inner ℝ u (y-p) = 1/4 * inner ℝ u (y-p) := by rw [hprod]
  rw [he]
  change φ y ≤ t
  linarith only [hq,hcancel,mul_le_mul_of_nonneg_left hs ha.le,
    mul_le_mul_of_nonpos_right hm hsign]

theorem tubeLevel_inner_spheres (hn : 1 ≤ n) (hk : Model.body K)
    (hr : 0 < r) (hroll : InnerSpheres K r)
    (hp : ContDiff ℝ ∞ k) (hs : Function.support k ⊆ ball 0 1)
    (hpos : ∀ z, 0 ≤ k z) (hm : ∫ z, k z = 1) (hh : 0 < h)
    (hh' : h ≤ r/4) (hb : Model.body S) (he : S = {y | tubeLevel K k h y ≤ t})
    (hsf : ∀ x ∈ frontier S, -(r/2) < signedSupport K x - h)
    (hgrad : ∀ x ∈ frontier S, 1/2 ≤ ‖gradient (tubeLevel K k h) x‖) :
    InnerSpheres S (tubeRollingRadius r) := by
  have ha : 0 < 1/r + r/8 := by positivity
  refine inner_spheres_of_level_upper hb he
    (tubeLevel_smooth_strict hn hk hp hs hpos hm hh).1 ha (tubeRollingRadius_pos hr)
    ?_ hgrad ?_
  · unfold tubeRollingRadius
    rw [← mul_div_assoc,mul_one,div_eq_div_iff (by positivity) (by norm_num)]
    ring
  intro x hx y
  refine (tubeLevel_quadratic_upper hn hk hr hroll hp hs hpos hm hh (hsf x hx) y).trans ?_
  exact add_le_add_right (mul_le_mul_of_nonneg_right (by linarith only [hh']) (sq_nonneg _)) _

/-- The uniform rolling conclusion holds with no quadratic support hypothesis.
If the limit body has such a support modulus, retain both on the same witness. -/
theorem convex_min_rolling_supply {v : ℝ} (hn : 1 ≤ n) (hv : 0 < v)
    (hg : Model.potential g) (hm : Model.convexMin g v K)
    (hc₀ : 0 < c) :
    ∃ R C M : ℝ, 0 < R ∧ 0 < C ∧ SmoothSupply g K
      (fun S => InnerSpheres S R ∧ (QuadraticSupport K c → ChordGeometry S C M)) := by
  obtain ⟨r,M,δ,k,hr,hM,hδ,hroll,hk,hsub,hpos,hint,_,hq⟩ :=
    convex_min_smooth_levels hn hv hg hm
  obtain ⟨p,s,hs,hball⟩ := signed_inner_ball hn hm.1
  have hp : signedSupport K p ≤ -s := hball (mem_closedBall_self hs.le)
  obtain ⟨T,hT⟩ := hm.1.1.exists_bound_of_continuousOn
    (continuous_id (X := Model.X n)).continuousOn
  have hD := signed_sublevel_compact hn hm.1 (r/4)
  obtain ⟨N,hN⟩ := hD.isBounded.exists_norm_le
  have hg' : Continuous g := continuousOn_univ.mp (hg.1.continuousOn isOpen_univ)
  obtain ⟨A,hA⟩ := hD.exists_bound_of_continuousOn hg'.continuousOn
  refine ⟨tubeRollingRadius r,tubeChordConstant c r |N|,surfacePressure K g + A + 1,
    tubeRollingRadius_pos hr,
    tubeChordConstant_pos hc₀ hr (abs_nonneg _),?_⟩
  intro ε hε
  let B := 2 + T^2/2
  have hB : 0 < B := by unfold B; positivity
  let e := min ε 1
  have he : 0 < e := lt_min hε one_pos
  obtain ⟨h,hh,hsmall⟩ := exists_between
    (show 0 < min (min δ ((1/4)/(4/r+|N|)))
      (min (min s (min (r/8) e) / B) (e / (M * (B+1)))) by positivity)
  obtain ⟨ht₀,hu⟩ := lt_min_iff.mp hsmall
  obtain ⟨hl,hs₀⟩ := lt_min_iff.mp ht₀
  obtain ⟨hb,hc⟩ := lt_min_iff.mp hu
  rw [lt_div_iff₀ hB,mul_comm h] at hb
  rw [lt_div_iff₀ (by positivity),mul_comm h] at hc
  rw [lt_div_iff₀ (by positivity),mul_comm h] at hs₀
  obtain ⟨hb₁,hb₂⟩ := lt_min_iff.mp hb
  obtain ⟨hb₃,hb₄⟩ := lt_min_iff.mp hb₂
  obtain ⟨hf,hess,hd,ht⟩ := hq h hh hl
  have hcv := tubeLevel_convex hn hm.1 hk hsub hpos hint hh
  obtain ⟨t,_,hbody,hvol,hlo,hhi,hsurf⟩ := select_convex_tube
    (p := p) (b := B*h) hn hm.1 hT hh le_rfl (by linarith only [hp,hb₁]) hf.continuous hcv hd
  let S := {x | tubeLevel K k h x ≤ t}
  have hne : ∀ x ∈ frontier S, gradient (tubeLevel K k h) x ≠ 0 := by
    intro x hx
    have hlow := (ht x ((hsurf x hx).trans_lt hb₃)).1
    exact norm_pos_iff.mp (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) hlow)
  obtain ⟨H,hH,hval,hgeom⟩ := level_shape_smooth_curvature hbody rfl hf hne hh
    (fun x _ => hess x)
  have herr (x) (hx : x ∈ frontier S) : |H x + g x - surfacePressure K g| ≤ e := by
    rw [hval hx]
    refine (ht x ((hsurf x hx).trans_lt hb₃)).2.trans ?_
    linarith only [hc,mul_le_mul_of_nonneg_left (hsurf x hx) hM.le]
  have hsd : S ⊆ {x | signedSupport K x ≤ r/4} :=
    fun x hx => (show signedSupport K x ≤ B*h from hhi hx).trans (by linarith only [hb₃,hr])
  have hb' : B*h ≤ ε := hb₄.le.trans (min_le_left _ _)
  have hh' : h ≤ r/4 := by
    unfold B at hb₃
    nlinarith only [hb₃,hr,hh,mul_nonneg (sq_nonneg T) hh.le]
  have hsf : ∀ x ∈ frontier S, -(r/2) < signedSupport K x - h := by
    intro x hx
    linarith only [(abs_le.mp (hsurf x hx)).1,hb₃,hh',hr]
  have hrS : InnerSpheres S (tubeRollingRadius r) :=
    tubeLevel_inner_spheres hn hm.1 hr hroll hk hsub hpos hint hh hh' hbody rfl hsf
      (fun x hx => (ht x ((hsurf x hx).trans_lt hb₃)).1)
  refine ⟨S,H,hbody,hvol,fun x hx => hlo (le_trans hx (neg_le_neg hb')),
    fun x hx => (show signedSupport K x ≤ B*h from hhi hx).trans hb',hH,hgeom,
    fun x hx => (herr x hx).trans (min_le_left _ _),hrS,?_⟩
  intro hq₀
  refine ⟨?_,?_⟩
  · exact tubeLevel_quadratic_support hn hm.1 hq₀ hc₀ hr hroll hk hsub hpos hint hh
      (abs_nonneg N) (fun x hx => (hN x (hsd hx)).trans (le_abs_self _)) hs₀.le hh'
      hbody rfl (fun _ hx => hsd hx) hsf hne
  · refine stationary_geometry_of_residual (hgeom (surfacePressure K g)) herr ?_
      (min_le_right _ _)
    intro x hx
    have ht' := hA x (hsd hx)
    rw [Real.norm_eq_abs] at ht'
    linarith only [(abs_le.mp ht').1]

theorem convex_min_chord_rolling_supply {v : ℝ} (hn : 1 ≤ n) (hv : 0 < v)
    (hg : Model.potential g) (hm : Model.convexMin g v K)
    (hc : 0 < c) (hq : QuadraticSupport K c) :
    ∃ R C M : ℝ, 0 < R ∧ 0 < C ∧ SmoothSupply g K
      (fun S => InnerSpheres S R ∧ ChordGeometry S C M) := by
  obtain ⟨R,C,M,hR,hC,hs⟩ := convex_min_rolling_supply hn hv hg hm hc
  refine ⟨R,C,M,hR,hC,?_⟩
  intro ε hε
  obtain ⟨S,H,hb,he,hl,hu,hd,hw,ht,hr,hg'⟩ := hs ε hε
  exact ⟨S,H,hb,he,hl,hu,hd,hw,ht,hr,hg' hq⟩

end Crossing.Contact
end

open Set MeasureTheory
open scoped ENNReal
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K : Set (Model.X n)} {g : Model.X n → ℝ} {v c : ℝ}
  {E S : ℕ → Set (Model.X n)} {d η ε : ℕ → ℝ}

theorem SquareFailure.calibrate_chord_rolling (h : SquareFailure g v K E S d η ε)
    (hn : 1 ≤ n) (hv : 0 < v) (hg : Model.potential g) (hm : Model.convexMin g v K)
    (hc : 0 < c) (hq : QuadraticSupport K c) :
    ∃ C R S' d', 0 < C ∧ 0 < R ∧ Nonempty (CalibratedFailure g v K E S' d' η ε) ∧
      (∀ j, QuadraticSupport (S' j) C) ∧ ∀ j, InnerSpheres (S' j) R := by
  obtain ⟨R,C,M,hR,hC,hsup⟩ := convex_min_chord_rolling_supply hn hv hg hm hc hq
  obtain ⟨S',d',hw,hs⟩ := h.calibrate_with hn hg hm hsup
  exact ⟨C,R,S',d',hC,hR,hw,fun j => (hs j).2.1,fun j => (hs j).1⟩

/-- The single remaining geometric hypothesis here is imposed on the
limiting body only, never on a transport plan or on the competitors. -/
theorem calibrated_chord_rolling_failure_of_no_constant
    (hn : 2 ≤ n) (hv : 0 < v) (hg : Model.potential g) (hm : Model.convexMin g v K)
    (hc : 0 < c) (hq : QuadraticSupport K c)
    (h : ¬ ∃ c : ℝ, 0 < c ∧ ∀ E, MeasurableSet E → volume E = ENNReal.ofReal v →
      Model.energy g K + (Model.bregman g K E : EReal) +
        ((c * (Model.asymmetry K E)^2 : ℝ) : EReal) ≤ Model.energy g E) :
    ∃ C R E S d η ε, 0 < C ∧ 0 < R ∧ Nonempty (CalibratedFailure g v K E S d η ε) ∧
      (∀ j, QuadraticSupport (S j) C) ∧ ∀ j, InnerSpheres (S j) R := by
  obtain ⟨E,S,d,η,ε,hf⟩ := square_failure_of_no_constant hn hv hg hm h
  obtain ⟨C,R,S',d',hC,hR,hw,hs⟩ := hf.calibrate_chord_rolling (by omega : 1 ≤ n) hv hg hm hc hq
  exact ⟨C,R,E,S',d',η,ε,hC,hR,hw,hs⟩

end Crossing.Contact
end
