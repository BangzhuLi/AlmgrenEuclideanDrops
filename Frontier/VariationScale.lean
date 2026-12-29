module

public import Frontier.VariationBody
public import Frontier.MeanZeroVariation

@[expose] public section

/-! Two-sided mass restoration by the exact origin-centred homothety
in restoredVariation. All bounds include both signs of the defect. -/

open Set Filter Metric MeasureTheory MeasureTheory.Measure
open scoped Topology ENNReal Pointwise
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K E : Set (Model.X n)} {g ψ : Model.X n → ℝ} {s v w r R B : ℝ}

/-- For either expansion or contraction, compare both lower powers
with the discrepancy of the full volume factor. -/
theorem repair_pow_control (hn : 1 ≤ n) (hs : 0 < s) :
    |s - 1| ≤ |s^n - 1| ∧ |s^(n-1) - 1| ≤ |s^n - 1| ∧
    |s^n - s^(n-1)| ≤ |s^n - 1| := by
  rcases le_total s 1 with h|h
  · have h₁ := pow_le_of_le_one hs.le h (by omega : n ≠ 0)
    have h₂ := pow_le_pow_of_le_one hs.le h (Nat.sub_le n 1)
    have h₃ : s^(n-1) ≤ 1 := pow_le_one₀ hs.le h
    rw [abs_of_nonpos (sub_nonpos.mpr h), abs_of_nonpos (sub_nonpos.mpr (h₁.trans h)),
      abs_of_nonpos (sub_nonpos.mpr h₃),abs_of_nonpos (sub_nonpos.mpr h₂)]
    exact ⟨by linarith,by linarith,by linarith⟩
  · have h₁ := le_self_pow₀ h (by omega : n ≠ 0)
    have h₂ := pow_le_pow_right₀ h (Nat.sub_le n 1)
    have h₃ : 1 ≤ s^(n-1) := one_le_pow₀ h
    rw [abs_of_nonneg (sub_nonneg.mpr h),abs_of_nonneg (sub_nonneg.mpr (h.trans h₁)),
      abs_of_nonneg (sub_nonneg.mpr h₃),abs_of_nonneg (sub_nonneg.mpr h₂)]
    exact ⟨by linarith,by linarith,by linarith⟩

/-- No assumption about the location of the origin relative to the body. -/
theorem body_smul_pos (he : Model.body E) (hs : 0 < s) : Model.body (s • E) := by
  refine ⟨he.1.smul s,he.2.1.smul s,?_⟩
  rw [interior_smul₀ hs.ne']
  obtain ⟨x,hx⟩ := he.2.2
  exact ⟨_,smul_mem_smul_set hx⟩

/-- The only smallness condition is a lower bound on the raw volume. -/
theorem repair_scale_spec (hn : 1 ≤ n) (hv : 0 < v) (he : Model.body E)
    (hw : v / 2 ≤ volume.real E) :
    let c := (v / volume.real E) ^ (n : ℝ)⁻¹
    0 < c ∧ c ≤ 2 ∧ c^n = v / volume.real E ∧ Model.body (c • E) ∧
      volume (c • E) = ENNReal.ofReal v := by
  intro c
  have hw' := (half_pos hv).trans_le hw
  have hp := div_pos hv hw'
  have hc : 0 < c := Real.rpow_pos_of_pos hp _
  have heq : c^n = v / volume.real E := Real.rpow_inv_natCast_pow hp.le (by omega)
  refine ⟨hc,?_,heq,body_smul_pos he hc,?_⟩
  · rcases le_total c 1 with h|h
    · exact h.trans (by norm_num)
    · exact ((le_self_pow₀ h (by omega : n ≠ 0)).trans_eq heq).trans
        ((div_le_iff₀ hw').mpr (by linarith only [hw]))
  · have hd : Module.finrank ℝ (Model.X n) = n := by simp [Model.X]
    have hvol : volume E = ENNReal.ofReal (volume.real E) :=
      (ENNReal.ofReal_toReal he.1.measure_lt_top.ne).symm
    rw [Measure.addHaar_smul_of_nonneg volume hc.le,hd,hvol,
      ← ENNReal.ofReal_mul (pow_nonneg hc.le _),heq,div_mul_cancel₀ _ hw'.ne']

/-- Uniform radial estimate from the two secants at the origin and
at twice x. This does not invoke a gradient of the convex potential. -/
theorem radial_potential_bound (hg : ConvexOn ℝ univ g) {x : Model.X n}
    (h₀ : |g 0| ≤ B) (h₁ : |g x| ≤ B) (h₂ : |g ((2 : ℝ) • x)| ≤ B)
    (hs : 0 < s) (hs' : s ≤ 2) : |g (s • x) - g x| ≤ 2*B*|s-1| := by
  by_cases h : s = 1
  · simp [h]
  let f := fun a : ℝ => g (a • x)
  have hf : ConvexOn ℝ univ f := by
    refine ⟨convex_univ,?_⟩
    intro a _ b _ v w hv hw hvw
    unfold f
    rw [smul_eq_mul,smul_eq_mul,add_smul,← smul_smul,← smul_smul]
    exact hg.2 (mem_univ _) (mem_univ _) hv hw hvw
  have hl := hf.secant_mono (mem_univ (1:ℝ)) (mem_univ (0:ℝ)) (mem_univ s)
    (by norm_num) h hs.le
  have hu := hf.secant_mono (mem_univ (1:ℝ)) (mem_univ s) (mem_univ (2:ℝ))
    h (by norm_num) hs'
  norm_num [f] at hl hu
  have hd : |(g (s • x) - g x) / (s-1)| ≤ 2*B := by
    apply abs_le.mpr
    constructor
    · linarith only [hl,(abs_le.mp h₀).2,(abs_le.mp h₁).1]
    · linarith only [hu,(abs_le.mp h₂).2,(abs_le.mp h₁).1]
  rw [abs_div] at hd
  exact (div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr h))).mp hd

/-- Estimate the bulk increment before multiplication by the Jacobian. -/
theorem repair_bulk_increment (hg : Model.potential g) (he : IsCompact E)
    (hb : ∀ x ∈ E, |g 0| ≤ B ∧ |g x| ≤ B ∧ |g ((2 : ℝ) • x)| ≤ B)
    (hs : 0 < s) (hs' : s ≤ 2) :
    |(∫ x in E, g (s • x)) - ∫ x in E, g x| ≤ 2*B*|s-1| * volume.real E ∧
    |∫ x in E, g x| ≤ B * volume.real E := by
  have hc := continuousOn_univ.mp (hg.1.continuousOn isOpen_univ)
  have hd : Continuous (fun x => g (s • x)) := hc.comp (show Continuous (fun x : Model.X n => s • x) by fun_prop)
  constructor
  · rw [← integral_sub (hd.continuousOn.integrableOn_compact he)
      (hc.continuousOn.integrableOn_compact he),← Real.norm_eq_abs]
    refine norm_setIntegral_le_of_norm_le_const he.measure_lt_top ?_
    intro x hx
    rw [Real.norm_eq_abs]
    obtain ⟨h₀,h₁,h₂⟩ := hb x hx
    exact radial_potential_bound hg.1 h₀ h₁ h₂ hs hs'
  · rw [← Real.norm_eq_abs]
    exact norm_setIntegral_le_of_norm_le_const he.measure_lt_top fun x hx => by
      rw [Real.norm_eq_abs]
      exact (hb x hx).2.1

private theorem repair_scalar_bound {P I J : ℝ} (hn : 1 ≤ n)
    (hs : 0 < s) (hw : 0 ≤ w) (hB : 0 ≤ B) (hI : |I| ≤ B*w)
    (hJ : |J-I| ≤ 2*B*|s-1| *w) :
    |(s^(n-1)*P + s^n*J) - (P + I)| ≤
      |s^n-1| * (|P+I| + B*w + 2*B*(s^n*w)) := by
  obtain ⟨ha,hb,hc⟩ := repair_pow_control hn hs
  have h₁ : |(s^(n-1)-1)*(P+I)| ≤ |s^n-1| * |P+I| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right hb (abs_nonneg _)
  have h₂ : |(s^n-s^(n-1))*I| ≤ |s^n-1| * (B*w) := by
    rw [abs_mul]
    exact mul_le_mul hc hI (abs_nonneg _) (abs_nonneg _)
  have h₃ : |s^n*(J-I)| ≤ |s^n-1| * (2*B*(s^n*w)) := by
    rw [abs_mul,abs_of_nonneg (pow_nonneg hs.le n)]
    calc
      _ ≤ s^n * (2*B*|s^n-1| *w) := mul_le_mul_of_nonneg_left
        (hJ.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha (by positivity)) hw))
        (pow_nonneg hs.le n)
      _ = _ := by ring
  rw [show (s^(n-1)*P + s^n*J) - (P+I) =
    (s^(n-1)-1)*(P+I) + (s^n-s^(n-1))*I + s^n*(J-I) by ring,
    mul_add |s^n-1|,mul_add |s^n-1|]
  exact (abs_add_le _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add h₁ h₂)) h₃)

/-- Exact scaling plus two radial secants control the change in energy
by the volume ratio. The bound uses the raw energy, not a uniform
perimeter estimate. -/
theorem repair_energy_control (hn : 1 ≤ n) (he : IsCompact E)
    (hp : Model.perimeter E < ⊤) (hg : Model.potential g)
    (hB : 0 ≤ B) (hb : ∀ x ∈ E, |g 0| ≤ B ∧ |g x| ≤ B ∧ |g ((2 : ℝ) • x)| ≤ B)
    (hs : 0 < s) (hs' : s ≤ 2) :
    |(Model.energy g (s • E)).toReal - (Model.energy g E).toReal| ≤
      |s^n-1| * (|(Model.energy g E).toReal| + B*volume.real E + 2*B*(s^n*volume.real E)) := by
  have hp' : Model.perimeter (s • E) < ⊤ := by
    rw [perimeter_smul hn E hs]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hp
  have hc := he.smul s
  have hr : (∫ x in s • E, g x) = s^n * ∫ x in E, g (s • x) := by
    rw [Measure.setIntegral_comp_smul_of_pos volume g E hs,smul_eq_mul,
      show Module.finrank ℝ (Model.X n) = n by simp [Model.X],
      ← mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ hs.ne'),one_mul]
  rw [energy_eq_real_bounded ⟨he.measurableSet,hp⟩ he.isBounded hg,
    energy_eq_real_bounded ⟨hc.measurableSet,hp'⟩ hc.isBounded hg,
    EReal.toReal_coe,EReal.toReal_coe,perimeter_smul hn E hs,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg hs.le _),hr]
  obtain ⟨hJ,hI⟩ := repair_bulk_increment hg he hb hs hs'
  exact repair_scalar_bound hn hs ENNReal.toReal_nonneg hB hI hJ


end Crossing.Contact
end
