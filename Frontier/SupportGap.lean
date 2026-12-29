module

public import Frontier.GeometricTrace

@[expose] public section

/-! Quadratic support separation from local strict curvature.
We work at a moving base point and a moving chord direction. -/

open Set Filter
open scoped Topology ContDiff
noncomputable section
namespace Crossing.Contact

private theorem support_taylor {f d a : ℝ → ℝ} {b t : ℝ}
    (ht : 0 < t)
    (hf : ∀ u ∈ Icc 0 t, HasDerivAt f (d u) u)
    (hd : ∀ u ∈ Icc 0 t, HasDerivAt d (a u) u)
    (ha : ∀ u ∈ Icc 0 t, 2*b ≤ a u) :
    f 0 + d 0 * t + b * t^2 ≤ f t := by
  let c := (f t - f 0 - d 0 * t) / t^2
  let F := fun u => f u - (d 0 * u + c * u^2)
  let D := fun u => d u - (d 0 + 2*c*u)
  let A := fun u => a u - 2*c
  have hF (u) (hu : u ∈ Icc 0 t) : HasDerivAt F (D u) u := by
    have h := ((hasDerivAt_id' u).const_mul (d 0)).add ((hasDerivAt_pow 2 u).const_mul c)
    convert (hf u hu).sub h using 1
    unfold D
    norm_num
    ring
  have hD (u) (hu : u ∈ Icc 0 t) : HasDerivAt D (A u) u := by
    simpa only [A,D,mul_one] using!
      (hd u hu).sub (((hasDerivAt_id' u).const_mul (2*c)).const_add (d 0))
  have hc : c * t^2 = f t - f 0 - d 0 * t := div_mul_cancel₀ _ (by positivity)
  have he : F 0 = F t := by
    simp only [F, hc]
    ring
  obtain ⟨u,hu,hez⟩ := exists_hasDerivAt_eq_zero ht
    (fun x hx => (hF x hx).continuousAt.continuousWithinAt)
    he (fun x hx => hF x ⟨hx.1.le,hx.2.le⟩)
  have hh : D 0 = D u := by rw [hez]; simp [D]
  obtain ⟨v,hv,hz⟩ := exists_hasDerivAt_eq_zero hu.1
    (fun x hx => (hD x ⟨hx.1,hx.2.trans hu.2.le⟩).continuousAt.continuousWithinAt)
    hh (fun x hx => hD x ⟨hx.1.le,(hx.2.trans hu.2).le⟩)
  have hbc : b ≤ c := by
    unfold A at hz
    linarith only [hz,ha v ⟨hv.1.le,(hv.2.trans hu.2).le⟩]
  linarith only [hc, mul_le_mul_of_nonneg_right hbc (sq_nonneg t)]

variable {n : ℕ} {K : Set (Model.X n)} {g φ : Model.X n → ℝ} {a : ℝ}
    {V : Model.X n → Model.X n} {x w : Model.X n}

private theorem support_grad_regular (h : ContDiffAt ℝ 2 φ x) :
    ContDiffAt ℝ 1 (gradient φ) x :=
  (InnerProductSpace.toDual ℝ (Model.X n)).symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp x
    (h.fderiv_right le_rfl)

private theorem support_hessian_pos (h : ContDiffAt ℝ 2 φ x)
    (hne : gradient φ x ≠ 0) (ht : inner ℝ (Model.normal φ x) w = 0)
    (hp : 0 < inner ℝ (fderiv ℝ (Model.normal φ) x w) w) :
    0 < inner ℝ (fderiv ℝ (gradient φ) x w) w := by
  have hg := (support_grad_regular h).differentiableAt one_ne_zero
  have hn := (normalized_level_regular h hne).1
  have he : gradient φ =ᶠ[𝓝 x] (fun y => ‖gradient φ y‖) • Model.normal φ := by
    filter_upwards [hg.continuousAt.eventually_ne hne] with y hy
    change gradient φ y = ‖gradient φ y‖ • Model.normal φ y
    simp only [Model.normal,smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr hy),one_smul]
  have hd := ((hg.norm ℝ hne).hasFDerivAt.smul hn.hasFDerivAt).congr_of_eventuallyEq he
  rw [hd.fderiv,add_apply,smul_apply,
    ContinuousLinearMap.smulRight_apply,inner_add_left,real_inner_smul_left,real_inner_smul_left,
    ht,mul_zero,add_zero]
  exact mul_pos (norm_pos_iff.mpr hne) hp

private theorem support_ray_bound {t b : ℝ} (ht : 0 < t) (hz : φ x = 0)
    (hs : φ (x + t • w) ≤ 0)
    (h : ∀ u ∈ Icc 0 t, ContDiffAt ℝ 2 φ (x + u • w) ∧
      2*b ≤ inner ℝ (fderiv ℝ (gradient φ) (x + u • w) w) w) :
    inner ℝ (gradient φ x) w ≤ -(b*t) := by
  let p := fun r : ℝ => x + r • w
  have hd (r : ℝ) : HasDerivAt p w r := by
    simpa only [one_smul] using (((hasDerivAt_id' r).smul_const w).const_add x)
  have hf (r) (hr : r ∈ Icc 0 t) : HasDerivAt (φ ∘ p) (inner ℝ (gradient φ (p r)) w) r :=
    ((h r hr).1.differentiableAt (by decide)).hasGradientAt.hasFDerivAt.comp_hasDerivAt r (hd r)
  have ha (r) (hr : r ∈ Icc 0 t) :
      HasDerivAt (fun u => inner ℝ (gradient φ (p u)) w)
      (inner ℝ (fderiv ℝ (gradient φ) (p r) w) w) r := by
    have hg := (support_grad_regular (h r hr).1).differentiableAt one_ne_zero
    simpa only [inner_zero_right,zero_add,Function.comp_apply] using
      ((hg.hasFDerivAt.comp_hasDerivAt r (hd r)).inner ℝ (hasDerivAt_const r w))
  have hu := support_taylor ht hf ha (fun u hu => (h u hu).2)
  simp only [Function.comp_apply,p,zero_smul,add_zero,hz,zero_add] at hu
  apply le_of_mul_le_mul_right _ ht
  linarith only [hu,hs]

private def admissible_chord (K : Set (Model.X n)) (V : Model.X n → Model.X n)
    (d : ℝ) (p : Model.X n × Model.X n) : Prop :=
  ∀ t : ℝ, 0 < t → t ≤ d → p.1 ∈ frontier K → p.1 + t • p.2 ∈ K →
    inner ℝ (V p.1) p.2 ≤ -(d*t)

private theorem support_tangent_local (h : StationaryGeometry g K a)
    (ho : ∀ y v, Outer K y v → V y = v)
    (hx : x ∈ frontier K) (hw : w ≠ 0) (ht : inner ℝ (V x) w = 0) :
    ∀ᶠ z : ℝ × Model.X n × Model.X n in 𝓝 (0,x,w), admissible_chord K V z.1 z.2 := by
  obtain ⟨U,φ,hU,hxU,hφ,hz,hr,hpos,_⟩ := h.2 x hx
  have hxφ : ContDiffAt ℝ 2 φ x := (hφ.contDiffAt (hU.mem_nhds hxU)).of_le (by norm_num)
  have ho' := (level_patch h.1 hU hφ hr hxU).2.2 hz
  have ht' : inner ℝ (Model.normal φ x) w = 0 := by rwa [← ho _ _ ho']
  let b := inner ℝ (fderiv ℝ (gradient φ) x w) w / 4
  have hb : 0 < b := div_pos (support_hessian_pos hxφ (hr x hxU).2 ht' (hpos w hw ht')) (by norm_num)
  let A := fun p : Model.X n × Model.X n => inner ℝ (fderiv ℝ (gradient φ) p.1 p.2) p.2
  have hA : ContinuousAt A (x,w) := by
    have hd := (support_grad_regular hxφ).continuousAt_fderiv one_ne_zero
    exact ((hd.comp continuousAt_fst).clm_apply continuousAt_snd).inner continuousAt_snd
  have hbA : 2*b < A (x,w) := by
    unfold A
    dsimp
    unfold b at *
    linarith only [hb]
  let q := fun z : ℝ × Model.X n × Model.X n => (z.2.1 + z.1 • z.2.2,z.2.2)
  have hq : Tendsto q (𝓝 (0,x,w)) (𝓝 (x,w)) := by
    have hc : Continuous q :=
      (continuous_snd.fst.add (continuous_fst.smul continuous_snd.snd)).prodMk continuous_snd.snd
    simpa only [q,zero_smul,add_zero] using hc.tendsto (0,x,w)
  have he : ∀ᶠ z in 𝓝 (0,x,w), (q z).1 ∈ U ∧ 2*b < A (q z) :=
    hq.eventually ((continuousAt_fst.eventually (hU.eventually_mem hxU)).and
      (hA.eventually (lt_mem_nhds hbA)))
  obtain ⟨r,hrp,hrr⟩ := Metric.eventually_nhds_iff.mp he
  have hgrad0 : ContinuousAt (fun z : ℝ × Model.X n × Model.X n => gradient φ z.2.1) (0,x,w) := by
      have hf : ContinuousAt (fun z : ℝ × Model.X n × Model.X n => z.2.1) (0,x,w) :=
        continuous_snd.fst.continuousAt
      have hg : ContinuousAt (gradient φ) x := (support_grad_regular hxφ).continuousAt
      have hh := hg.comp hf
      exact hh
  have hgrad : ContinuousAt (fun z : ℝ × Model.X n × Model.X n =>
      ‖gradient φ z.2.1‖ * z.1) (0,x,w) :=
    hgrad0.norm.mul continuousAt_fst
  have hgrad' : ∀ᶠ z : ℝ × Model.X n × Model.X n in 𝓝 (0,x,w), ‖gradient φ z.2.1‖ * z.1 < b :=
    hgrad.eventually (gt_mem_nhds (by simpa only [mul_zero] using hb))
  filter_upwards [hgrad',Metric.ball_mem_nhds (0,x,w) hrp] with z hgb hdist
  rcases z with ⟨d,y,v⟩
  change ‖gradient φ y‖ * d < b at hgb
  rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff,Real.dist_eq,sub_zero] at hdist
  intro t ht0 htd hy hyK
  have he' (u : ℝ) (hu : u ∈ Icc 0 t) :
      y + u • v ∈ U ∧ 2*b < inner ℝ (fderiv ℝ (gradient φ) (y + u • v) v) v := by
    apply hrr (y := (u,y,v))
    rw [Prod.dist_eq,max_lt_iff,Real.dist_eq,sub_zero,abs_of_nonneg hu.1]
    exact ⟨hu.2.trans_lt (htd.trans_lt ((le_abs_self d).trans_lt hdist.1)),hdist.2⟩
  have hyU : y ∈ U := by simpa only [zero_smul,add_zero] using (he' 0 (left_mem_Icc.mpr ht0.le)).1
  have hz' := (level_patch h.1 hU hφ hr hyU).1.mpr hy
  have hq' := (level_patch h.1 hU hφ hr hyU).2.2 hz'
  have hfin := (hr _ (he' t (right_mem_Icc.mpr ht0.le)).1).1.mp hyK
  have hlin := support_ray_bound (b := b) ht0 hz' hfin (fun u hu =>
    ⟨(hφ.contDiffAt (hU.mem_nhds (he' u hu).1)).of_le (by norm_num),(he' u hu).2.le⟩)
  change inner ℝ (V y) v ≤ -(d*t)
  rw [ho _ _ hq', Model.normal, real_inner_smul_left, inv_mul_le_iff₀ (norm_pos_iff.mpr (hr y hyU).2)]
  exact hlin.trans (by rw [mul_neg,← mul_assoc]; exact neg_le_neg (mul_le_mul_of_nonneg_right hgb.le ht0.le))

private theorem support_chord_uniform (h : StationaryGeometry g K a) (hV : Continuous V)
    (ho : ∀ y v, Outer K y v → V y = v) :
    ∃ d : ℝ, 0 < d ∧ ∀ x ∈ frontier K, ∀ w, ‖w‖ = 1 → admissible_chord K V d (x,w) := by
  have hk : IsCompact (frontier K) :=
    h.1.1.of_isClosed_subset isClosed_frontier h.1.1.isClosed.frontier_subset
  have hK := hk.prod (isCompact_sphere (0 : Model.X n) 1)
  have he : ∀ᶠ d : ℝ in 𝓝 0, ∀ p ∈ frontier K ×ˢ Metric.sphere (0 : Model.X n) 1,
      admissible_chord K V d p := by
    apply hK.eventually_forall_of_forall_eventually
    rintro ⟨x,w⟩ ⟨hx,hw⟩
    have hw1 : ‖w‖ = 1 := by simpa only [Metric.mem_sphere,dist_zero_right] using hw
    rcases lt_trichotomy (inner ℝ (V x) w) 0 with hneg|hzero|hpos
    · have hv : Continuous (fun z : ℝ × Model.X n × Model.X n =>
          inner ℝ (V z.2.1) z.2.2 + z.1^2) :=
        ((hV.comp continuous_snd.fst).inner continuous_snd.snd).add (continuous_fst.pow 2)
      have hnear : ∀ᶠ z : ℝ × Model.X n × Model.X n in 𝓝 (0,x,w),
          inner ℝ (V z.2.1) z.2.2 + z.1^2 < 0 :=
        hv.continuousAt.eventually (gt_mem_nhds (by simpa using hneg))
      filter_upwards [hnear] with z hz
      intro t ht htd _ _
      linarith only [hz,mul_le_mul_of_nonneg_left htd (ht.le.trans htd)]
    · exact support_tangent_local h ho hx (norm_ne_zero_iff.mp (by rw [hw1]; exact one_ne_zero)) hzero
    · have hv : Continuous (fun z : ℝ × Model.X n × Model.X n =>
          inner ℝ (V z.2.1) z.2.2) :=
        (hV.comp continuous_snd.fst).inner continuous_snd.snd
      have hnear : ∀ᶠ z : ℝ × Model.X n × Model.X n in 𝓝 (0,x,w),
          0 < inner ℝ (V z.2.1) z.2.2 :=
        hv.continuousAt.eventually (lt_mem_nhds hpos)
      filter_upwards [hnear] with z hz
      intro t ht _ hy hyK
      obtain ⟨u,hu⟩ := frontier_outer h.1.1.isClosed h.1.2.1 h.1.2.2 hy
      have hle := hu.2.2 _ hyK
      rw [add_sub_cancel_left,real_inner_smul_right,← ho _ _ hu] at hle
      exact False.elim ((mul_pos ht hz).not_ge hle)
  have hpos : ∀ᶠ d : ℝ in 𝓝[>] 0, 0 < d := self_mem_nhdsWithin
  obtain ⟨d,hd,hd'⟩ := (hpos.and (he.filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨d,hd,fun x hx w hw => hd' (x,w) ⟨hx,Metric.mem_sphere.mpr (by rwa [dist_zero_right])⟩⟩

/-- Positive tangential curvature yields one quadratic support constant valid
for every supporting pair and every chord in the closed body. -/
theorem geometric_support_gap (h : StationaryGeometry g K a) (hV : Continuous V)
    (ho : ∀ y v, Outer K y v → V y = v) :
    ∃ c : ℝ, 0 < c ∧ ∀ y v, Outer K y v → ∀ z ∈ K, c * ‖z-y‖^2 ≤ inner ℝ v (y-z) := by
  obtain ⟨d,hd,hgap⟩ := support_chord_uniform h hV ho
  obtain ⟨R,hR⟩ := h.1.1.isBounded.exists_norm_le
  let s := d / (d + 2*|R|)
  have hs : 0 < s := by unfold s; positivity
  have hs1 : s ≤ 1 := (div_le_one (by positivity)).mpr (by linarith [abs_nonneg R])
  refine ⟨d*s,mul_pos hd hs,?_⟩
  intro y v hy z hz
  by_cases he : z = y
  · simp [he]
  have hr : 0 < ‖z-y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr he)
  have hb : ‖z-y‖ ≤ d + 2*|R| := by
    exact (norm_sub_le _ _).trans (by linarith only [hR z hz,hR y hy.1,le_abs_self R,hd])
  have hstep : s * ‖z-y‖ ≤ d := by
    exact (mul_le_mul_of_nonneg_left hb hs.le).trans_eq (div_mul_cancel₀ _ (by positivity))
  let u := ‖z-y‖⁻¹ • (z-y)
  have hu : ‖u‖ = 1 := by
    unfold u
    rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ hr.ne']
  have hmem : y + (s*‖z-y‖) • u ∈ K := by
    unfold u
    rw [smul_smul,mul_assoc,mul_inv_cancel₀ hr.ne',mul_one]
    exact h.1.2.1.add_smul_sub_mem hy.1 hz ⟨hs.le,hs1⟩
  have hi : inner ℝ (V y) u ≤ -(d * (s*‖z-y‖)) :=
    hgap y (outer_on_frontier hy) u hu _ (mul_pos hs hr) hstep (outer_on_frontier hy) hmem
  unfold u at hi
  rw [ho _ _ hy,real_inner_smul_right,inv_mul_le_iff₀ hr, inner_sub_right] at hi
  rw [inner_sub_right]
  linarith only [hi]

/-- No global normal field is required as input. -/
theorem geometric_support_gap_of_stationary (h : StationaryGeometry g K a) :
    ∃ c : ℝ, 0 < c ∧ ∀ y v, Outer K y v → ∀ z ∈ K, c * ‖z-y‖^2 ≤ inner ℝ v (y-z) := by
  obtain ⟨V,hV,ho⟩ := geometric_normal h
  exact geometric_support_gap h hV.continuous ho

end Crossing.Contact
end
