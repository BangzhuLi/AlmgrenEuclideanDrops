module

public import Frontier.AffineScales

@[expose] public section

/-! An interior affine approximation of order t^(2k+4) on a ball of
radius t^(k+3) controls oscillations of a known derivative on the same
scale. This power form can be iterated without real exponents. -/
open Set Filter Metric
open scoped Topology ContDiff
noncomputable section
namespace Crossing.Contact

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : E → F} {x : E} {k : ℕ} {C r s t : ℝ} {D : Set E}

def PowerAffine (V : E → F) (x : E) (A : E →L[ℝ] F) (k : ℕ) (C t : ℝ) : Prop :=
  ∀ w, ‖w‖ ≤ t^(k+3) → ‖V (x+w) - V x - A w‖ ≤ C * (t^(k+2))^2

def PowerOscillation (V : E → F) (D : Set E) (k : ℕ) : Prop :=
  ∃ ρ C : ℝ, 0 < ρ ∧ 0 ≤ C ∧ ∀ x ∈ D, ∀ y ∈ D, ∀ t, 0 < t → t ≤ ρ →
    ‖y-x‖ ≤ t^(k+2) → ‖fderiv ℝ V x - fderiv ℝ V y‖ ≤ C * t^k

private theorem power_compare {A B : E →L[ℝ] F} (hC : 0 ≤ C)
    (ht : 0 < t) (ha : PowerAffine V x A k C t) (hb : PowerAffine V x B k C (t/2)) :
    ‖A - B‖ ≤ (2 * 2^(k+3) * C) * t^(k+1) := by
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro v hv
  let w := (t/2)^(k+3) • v
  have hw : ‖w‖ ≤ (t/2)^(k+3) := by
    unfold w
    rw [norm_smul_of_nonneg (by positivity),hv,mul_one]
  have h₁ := ha w (hw.trans (pow_le_pow_left₀ (half_pos ht).le (half_le_self ht.le) _))
  have h₂ : ‖V (x+w) - V x - B w‖ ≤ C * (t^(k+2))^2 :=
    (hb _ hw).trans (by gcongr; exact half_le_self ht.le)
  have h₃ : (t/2)^(k+3) * ‖(A-B) v‖ ≤ C*(t^(k+2))^2 + C*(t^(k+2))^2 := by
    rw [← norm_smul_of_nonneg (by positivity : 0 ≤ (t/2)^(k+3)),← map_smul]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (V (x+w) - V x) _).trans ?_
    exact add_le_add ((norm_sub_rev _ _).trans_le h₁) h₂
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (t/2)^(k+3))
  refine h₃.trans_eq ?_
  rw [div_pow]
  field_simp
  ring

private theorem power_at_derivative (hC : 0 ≤ C) (ht : 0 < t) (htr : t ≤ r)
    (hd : DifferentiableAt ℝ V x)
    (ha : ∀ s, 0 < s → s ≤ r → ∃ A, PowerAffine V x A k C s) :
    PowerAffine V x (fderiv ℝ V x) k ((1 + 4*2^(k+3))*C) t := by
  let J := fderiv ℝ V x
  let B : ℝ := 4*2^(k+3)*C
  have hB : 0 ≤ B := by unfold B; positivity
  have hBC : C ≤ B := by
    unfold B
    have hh : (1:ℝ) ≤ 2^(k+3) := one_le_pow₀ (by norm_num)
    simpa only [one_mul] using mul_le_mul_of_nonneg_right
      (show (1:ℝ) ≤ 4*2^(k+3) by linarith only [hh]) hC
  obtain ⟨A,hA⟩ := ha t ht htr
  have hlim : ‖A-J‖ ≤ B*t^(k+1) := by
    apply le_of_forall_pos_le_add
    intro ε hε
    have hJ : HasFDerivAt V J x := hd.hasFDerivAt
    rw [hasFDerivAt_iff_isLittleO_nhds_zero,Asymptotics.isLittleO_iff] at hJ
    obtain ⟨δ,hδ,hsmall⟩ := Metric.eventually_nhds_iff.mp (hJ hε)
    let d := min 1 (δ/2)
    have hd' : 0 < d := by unfold d; positivity
    obtain ⟨m,hm⟩ := exists_nat_gt (t/d)
    have hbound : t ≤ ((m:ℝ)+1)*d := by
      linarith only [(div_lt_iff₀ hd').mp hm,hd']
    clear hm
    have hbase (s : ℝ) (hs : 0 < s) (hsd : s ≤ d) (P : E →L[ℝ] F)
        (hp : PowerAffine V x P k C s) : ‖P-J‖ ≤ B*s^(k+1) + ε := by
      apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
      intro v hv
      let w := s^(k+3) • v
      have hw : ‖w‖ = s^(k+3) := by
        unfold w
        rw [norm_smul_of_nonneg (by positivity),hv,mul_one]
      have hwδ : dist w 0 < δ := by
        rw [dist_zero_right,hw]
        refine lt_of_le_of_lt (pow_le_of_le_one hs.le (hsd.trans (min_le_left _ _))
          (by omega : k+3 ≠ 0)) ?_
        exact (hsd.trans (min_le_right _ _)).trans_lt (half_lt_self hδ)
      have he : ‖V (x+w) - V x - J w‖ ≤ ε * ‖w‖ := hsmall hwδ
      apply le_of_mul_le_mul_left _ (by positivity : 0 < s^(k+3))
      rw [← norm_smul_of_nonneg (by positivity : 0 ≤ s^(k+3)),← map_smul]
      refine (norm_sub_le_norm_sub_add_norm_sub _ (V (x+w)-V x) _).trans ?_
      apply (add_le_add ((norm_sub_rev _ _).trans_le (hp w hw.le)) he).trans
      rw [hw]
      exact (add_le_add (mul_le_mul_of_nonneg_right hBC (sq_nonneg _)) (le_refl _)).trans_eq
        (by ring)
    induction m generalizing t A with
    | zero =>
      apply hbase t ht _ A hA
      simpa using hbound
    | succ m ih =>
      have hstep : t/2 ≤ ((m:ℝ)+1)*d := by
        rw [Nat.cast_succ] at hbound
        linarith only [hbound,mul_nonneg (Nat.cast_nonneg (α := ℝ) m) hd'.le]
      have hmid : t/2 ≤ r := (half_le_self ht.le).trans htr
      obtain ⟨P,hP⟩ := ha (t/2) (half_pos ht) hmid
      have hrec := ih (t := t/2) (A := P) (half_pos ht) hmid hP hstep
      have hδ' : (t/2)^(k+1) ≤ t^(k+1)/2 := by
        rw [pow_succ,pow_succ]
        exact (mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (half_pos ht).le (half_le_self ht.le) k)
          (half_pos ht).le).trans_eq (by ring)
      have hc : ‖A-P‖ ≤ B*t^(k+1)/2 :=
        (power_compare hC ht hA hP).trans_eq (by unfold B; ring)
      exact (norm_sub_le_norm_sub_add_norm_sub _ P _).trans
        (by linarith only [hc,hrec,mul_le_mul_of_nonneg_left hδ' hB])
  intro w hw
  refine (norm_sub_le_norm_sub_add_norm_sub _ (A w) _).trans ?_
  refine (add_le_add (hA w hw) (((A-J).le_opNorm w).trans
    (mul_le_mul hlim hw (norm_nonneg _) (by positivity)))).trans_eq ?_
  unfold B
  ring

private theorem power_different_center {y : E} {A B : E →L[ℝ] F} (hC : 0 ≤ C)
    (ht : 0 < t) (hd : ‖y - x‖ ≤ t^(k+3))
    (ha : PowerAffine V x A k C (2*t)) (hb : PowerAffine V y B k C (2*t)) :
    ‖A - B‖ ≤ (3*(2^(k+2))^2*C)*t^(k+1) := by
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro v hv
  let z := t^(k+3) • v
  let d := y-x
  have hz : ‖z‖ ≤ t^(k+3) := by
    unfold z
    rw [norm_smul_of_nonneg (by positivity),hv,mul_one]
  have hex : (2:ℝ) ≤ 2^(k+3) := by
    simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
      (by omega : 1 ≤ k+3)
  have hdz : ‖d+z‖ ≤ (2*t)^(k+3) :=
    (norm_add_le d z).trans ((add_le_add hd hz).trans
      (by rw [mul_pow]; linarith only [mul_le_mul_of_nonneg_right hex (show 0 ≤ t^(k+3) by positivity)]))
  have hh : t^(k+3) ≤ (2*t)^(k+3) := pow_le_pow_left₀ ht.le (by linarith) _
  have h₁ := ha d (hd.trans hh)
  have h₂ := ha (d+z) hdz
  have h₃ := hb z (hz.trans hh)
  have x_add_d : x+d = y := by unfold d; abel
  have heq : (A-B) z = (V (x+d) - V x - A d - (V (x+(d+z)) - V x - A (d+z))) +
      (V (y+z) - V y - B z) := by
    change A z - B z = _
    rw [← add_assoc,x_add_d,map_add]
    abel
  have h₄ : t^(k+3) * ‖(A-B) v‖ ≤ t^(k+3)*((3*(2^(k+2))^2*C)*t^(k+1)) := by
    rw [← norm_smul_of_nonneg (by positivity : 0 ≤ t^(k+3)),← map_smul,heq]
    apply (norm_add_le _ _).trans
    apply (add_le_add ((norm_sub_le _ _).trans (add_le_add h₁ h₂)) h₃).trans
    exact le_of_eq (by rw [mul_pow]; ring)
  exact le_of_mul_le_mul_left h₄ (by positivity)

theorem power_oscillation_of_affine (hr : 0 < r) (hC : 0 ≤ C)
    (hd : ∀ x ∈ D, DifferentiableAt ℝ V x)
    (h : ∀ x ∈ D, ∀ t, 0 < t → t ≤ r → ∃ A, PowerAffine V x A k C t) :
    PowerOscillation V D (k+1) := by
  let B : ℝ := (1 + 4*2^(k+3))*C
  have hB : 0 ≤ B := by unfold B; positivity
  refine ⟨r/2,3*(2^(k+2))^2*B,by positivity,by positivity,?_⟩
  intro x hx y hy t ht htr hxy
  have h₂ : 2*t ≤ r := by linarith only [htr]
  exact power_different_center hB ht hxy
    (power_at_derivative hC (by positivity) h₂ (hd x hx) (h x hx))
    (power_at_derivative hC (by positivity) h₂ (hd y hy) (h y hy))

end Crossing.Contact
end
