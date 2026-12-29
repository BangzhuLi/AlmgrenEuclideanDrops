module

public import Frontier.TangentGraphEuler

@[expose] public section

/-! Sixth-order scale parameter for a first derivative with
1/6-Hölder modulus. This criterion does not assume differentiability. -/
open Set Filter Metric
open scoped Topology ContDiff
noncomputable section
namespace Crossing.Contact

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : E → F} {x : E} {C r s t : ℝ} {D : Set E}

def AffineAtScale6 (V : E → F) (x : E) (A : E →L[ℝ] F) (C t : ℝ) : Prop :=
  ∀ w, ‖w‖ ≤ t^6 → ‖V (x+w) - V x - A w‖ ≤ C * t^7

private theorem affine6_same_center {A B : E →L[ℝ] F} (hC : 0 ≤ C)
    (hs : 0 < s) (hst : s ≤ t) (hnear : t ≤ 2*s)
    (ha : AffineAtScale6 V x A C t) (hb : AffineAtScale6 V x B C s) :
    ‖A - B‖ ≤ 128*C*t := by
  have ht := hs.trans_le hst
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro v hv
  let w := s^6 • v
  have hw : ‖w‖ ≤ s^6 := by
    unfold w
    rw [norm_smul_of_nonneg (by positivity),hv,mul_one]
  have h₁ := ha w (hw.trans (pow_le_pow_left₀ hs.le hst 6))
  have h₂ := hb w hw
  have h₃ : ‖A w - B w‖ ≤ C*t^7 + C*s^7 := by
    refine (norm_sub_le_norm_sub_add_norm_sub _ (V (x+w) - V x) _).trans ?_
    exact add_le_add ((norm_sub_rev _ _).trans_le h₁) h₂
  have h₄ : s^6 * ‖(A-B) v‖ ≤ C*t^7 + C*s^7 := by
    rw [← norm_smul_of_nonneg (by positivity : 0 ≤ s^6),← map_smul]
    exact h₃
  apply le_of_mul_le_mul_left _ (by positivity : 0 < s^6)
  calc
    _ ≤ C*t^7 + C*s^7 := h₄
    _ ≤ 2*C*t*t^6 := by
      linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.le hst 7) hC]
    _ ≤ 2*C*t*(2*s)^6 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.le hnear _) (by positivity)
    _ = _ := by ring

private theorem affine6_large_small (hC : 0 ≤ C)
    {A : ℝ → E →L[ℝ] F}
    (ha : ∀ t, 0 < t → t ≤ r → AffineAtScale6 V x (A t) C t)
    (hs : 0 < s) (hst : s ≤ t) (ht : t ≤ r) :
    ‖A t - A s‖ ≤ 256*C*t := by
  obtain ⟨m,hm⟩ := exists_nat_gt (t/s)
  have haux : t ≤ ((m:ℝ)+1)*s := by
    linarith only [(div_lt_iff₀ hs).mp hm,hs]
  clear hm
  induction m generalizing t with
  | zero =>
    have ht' := hs.trans_le hst
    have hnear : t ≤ 2*s := by norm_num at haux; linarith
    exact (affine6_same_center hC hs hst hnear (ha _ ht' ht) (ha _ hs (hst.trans ht))).trans
      (by linarith only [mul_nonneg hC ht'.le])
  | succ m ih =>
    have ht' := hs.trans_le hst
    by_cases hnear : t ≤ 2*s
    · exact (affine6_same_center hC hs hst hnear (ha _ ht' ht) (ha _ hs (hst.trans ht))).trans
        (by linarith only [mul_nonneg hC ht'.le])
    have hmid : t/2 ≤ r := (half_le_self ht'.le).trans ht
    have hstep : t/2 ≤ ((m:ℝ)+1)*s := by
      rw [Nat.cast_succ] at haux
      linarith only [haux,mul_nonneg (Nat.cast_nonneg (α := ℝ) m) hs.le]
    have hsmall := ih (t := t/2) (by linarith only [not_le.mp hnear]) hmid hstep
    have hlarge := affine6_same_center hC (half_pos ht') (half_le_self ht'.le)
      (by linarith) (ha _ ht' ht) (ha _ (half_pos ht') hmid)
    exact (norm_sub_le_norm_sub_add_norm_sub _ (A (t/2)) _).trans
      (by linarith only [hsmall,hlarge])


private theorem small_scale_linear_six {k ε : ℝ} (hk : 0 ≤ k) (ht : 0 < t)
    (ht' : t ≤ ε / (k+1)) : k*t < ε := by
  linarith only [ht,(le_div_iff₀ (by positivity : 0 < k+1)).mp ht']

variable [CompleteSpace F]

theorem derivative_of_affine6_scales (hr : 0 < r) (hC : 0 ≤ C)
    (h : ∀ t, 0 < t → t ≤ r → ∃ A, AffineAtScale6 V x A C t) :
    DifferentiableAt ℝ V x ∧
      ∀ t, 0 < t → t ≤ r → AffineAtScale6 V x (fderiv ℝ V x) (257*C) t := by
  classical
  choose! A hA using h
  have hcy : Cauchy (Filter.map A (𝓝[>] (0:ℝ))) := by
    refine Metric.cauchy_iff.mpr ⟨inferInstance,?_⟩
    intro ε hε
    let δ := min r (ε/(256*C+1))
    have hδ : 0 < δ := by unfold δ; positivity
    have hh : ∀ t ∈ Ioo 0 δ, ∀ s, 0 < s → s ≤ t → ‖A t - A s‖ < ε := by
      intro t ht s hs hst
      exact (affine6_large_small hC hA hs hst (ht.2.le.trans (min_le_left _ _))).trans_lt
        (small_scale_linear_six (by positivity) ht.1 (ht.2.le.trans (min_le_right _ _)))
    refine ⟨A '' Ioo 0 δ,?_,?_⟩
    · exact Filter.mem_map.mpr (mem_of_superset (Ioo_mem_nhdsGT hδ) (subset_preimage_image _ _))
    · rintro _ ⟨t,ht,rfl⟩ _ ⟨s,hs,rfl⟩
      rw [dist_eq_norm]
      rcases le_total s t with hst|hst
      · exact hh _ ht _ hs.1 hst
      · rw [norm_sub_rev]
        exact hh _ hs _ ht.1 hst
  obtain ⟨J,hJ⟩ := cauchy_map_iff_exists_tendsto.mp hcy
  have happrox (t : ℝ) (ht : 0 < t) (htr : t ≤ r) : AffineAtScale6 V x J (257*C) t := by
    have hlim : ‖A t - J‖ ≤ 256*C*t := by
      apply le_of_tendsto (tendsto_const_nhds.sub hJ).norm
      filter_upwards [Ioo_mem_nhdsGT ht] with s hs
      exact affine6_large_small hC hA hs.1 hs.2.le htr
    intro w hw
    calc
      _ ≤ ‖V (x+w) - V x - A t w‖ + ‖A t w - J w‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ C*t^7 + 256*C*t*t^6 := add_le_add (hA _ ht htr w hw)
        (((A t - J).le_opNorm w).trans (mul_le_mul hlim hw (norm_nonneg _) (by positivity)))
      _ = _ := by ring
  have hd : HasFDerivAt V J x := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero,Asymptotics.isLittleO_iff]
    intro ε hε
    let δ := min r (ε/(257*C+1))
    have hδ : 0 < δ := by unfold δ; positivity
    filter_upwards [Metric.ball_mem_nhds (0:E) (by positivity : 0 < δ^6)] with w hw
    rw [mem_ball,dist_zero_right] at hw
    by_cases hw0 : w = 0
    · simp [hw0]
    let s := ‖w‖ ^ ((6:ℝ)⁻¹)
    have hs : 0 < s := Real.rpow_pos_of_pos (norm_pos_iff.mpr hw0) _
    have heq : s^6 = ‖w‖ := by
      simpa [s] using Real.rpow_inv_natCast_pow (norm_nonneg w) (by decide : (6:ℕ) ≠ 0)
    have hsd : s < δ := lt_of_not_ge fun h =>
      (not_le.mpr hw) ((pow_le_pow_left₀ hδ.le h _).trans_eq heq)
    apply (happrox s hs (hsd.le.trans (min_le_left _ _)) w heq.symm.le).trans
    calc
      _ = (257*C*s)*‖w‖ := by rw [← heq]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (small_scale_linear_six (by positivity) hs (hsd.le.trans (min_le_right _ _))).le (norm_nonneg w)
  exact ⟨hd.differentiableAt,by rw [hd.fderiv]; exact happrox⟩


omit [CompleteSpace F] in
private theorem affine6_different_center {y : E} {A B : E →L[ℝ] F} (hC : 0 ≤ C)
    (ht : 0 < t) (hd : ‖y - x‖ ≤ t^6)
    (ha : AffineAtScale6 V x A C (2*t)) (hb : AffineAtScale6 V y B C (2*t)) :
    ‖A - B‖ ≤ 384*C*t := by
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro v hv
  let z := t^6 • v
  let d := y-x
  have hz : ‖z‖ ≤ t^6 := by
    unfold z
    rw [norm_smul_of_nonneg (by positivity),hv,mul_one]
  have hdz : ‖d+z‖ ≤ (2*t)^6 :=
    (norm_add_le d z).trans ((add_le_add hd hz).trans
      (by linarith only [show 0 ≤ t^6 by positivity]))
  have hh : t^6 ≤ (2*t)^6 := pow_le_pow_left₀ ht.le (by linarith) _
  have h₁ := ha d (hd.trans hh)
  have h₂ := ha (d+z) hdz
  have h₃ := hb z (hz.trans hh)
  have x_add_d : x+d = y := by unfold d; abel
  have heq : (A-B) z = (V (x+d) - V x - A d - (V (x+(d+z)) - V x - A (d+z))) +
      (V (y+z) - V y - B z) := by
    change A z - B z = _
    rw [← add_assoc,x_add_d,map_add]
    abel
  have h₄ : t^6 * ‖(A-B) v‖ ≤ t^6*(384*C*t) := by
    rw [← norm_smul_of_nonneg (by positivity : 0 ≤ t^6),← map_smul,heq]
    apply (norm_add_le _ _).trans
    apply (add_le_add ((norm_sub_le _ _).trans (add_le_add h₁ h₂)) h₃).trans
    exact le_of_eq (by ring)
  exact le_of_mul_le_mul_left h₄ (by positivity)

/-- The derivative has a 1/6-Hölder modulus, expressed in polynomial scales. -/
theorem fderiv_oscillation_of_affine6_scales (hr : 0 < r) (hC : 0 ≤ C)
    (h : ∀ x ∈ D, ∀ t, 0 < t → t ≤ r → ∃ A, AffineAtScale6 V x A C t)
    {y : E} (hx : x ∈ D) (hy : y ∈ D)
    (ht : 0 < t) (htr : 2*t ≤ r) (hd : ‖y-x‖ ≤ t^6) :
    ‖fderiv ℝ V x - fderiv ℝ V y‖ ≤ 98688*C*t := by
  have ht' : 0 < 2*t := by positivity
  refine (affine6_different_center (by positivity : 0 ≤ 257*C) ht hd
    ((derivative_of_affine6_scales hr hC (h x hx)).2 _ ht' htr)
    ((derivative_of_affine6_scales hr hC (h y hy)).2 _ ht' htr)).trans_eq ?_
  ring

theorem contDiffOn_of_affine6_scales (ho : IsOpen D) (hr : 0 < r) (hC : 0 ≤ C)
    (h : ∀ x ∈ D, ∀ t, 0 < t → t ≤ r → ∃ A, AffineAtScale6 V x A C t) :
    ContDiffOn ℝ 1 V D := by
  have hc : ContinuousOn (fderiv ℝ V) D := by
    intro x hx
    apply Metric.continuousWithinAt_iff.mpr
    intro ε hε
    let δ := min (r/2) (ε/(98688*C+1))
    have hδ : 0 < δ := by unfold δ; positivity
    have hδr : 2*δ ≤ r := by linarith only [show δ ≤ r/2 from min_le_left _ _]
    refine ⟨δ^6,by positivity,?_⟩
    intro y hy hxy
    rw [dist_eq_norm] at hxy ⊢
    rw [norm_sub_rev]
    exact (fderiv_oscillation_of_affine6_scales hr hC h hx hy hδ hδr hxy.le).trans_lt
      (small_scale_linear_six (by positivity) hδ (min_le_right _ _))
  rw [show (1 : ℕ∞ω) = (0:ℕ∞ω) + 1 by simp,contDiffOn_succ_iff_fderiv_of_isOpen ho]
  exact ⟨fun x hx => (derivative_of_affine6_scales hr hC (h x hx)).1.differentiableWithinAt,
    by simp,contDiffOn_zero.mpr hc⟩

end Crossing.Contact
end
