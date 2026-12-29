module

public import Frontier.QuadraticWeakTest
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section
open Set MeasureTheory MeasureTheory.Measure Filter Metric
open scoped Topology ENNReal ContDiff
noncomputable section
namespace Crossing.Contact


variable {n : ℕ} {E U V : Set (Model.X n)} {Z : Model.X n → Model.X n}
    {e f : Model.X n → ℝ} {b d D B r : ℝ} {v w : Model.X n}


/-- A translated test has exactly the original quadratic cost. -/
private theorem weak_shifted (h : QuadraticWeakTest U Z d)
    (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) (ht : tsupport f ⊆ V)
    (h1 : ∀ y, |f y| ≤ 1) (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1)
    {a : Model.X n} (ha : ∀ y ∈ V, y-a ∈ U) :
    |∫ y, fderiv ℝ f y v * inner ℝ (Z (y-a)) w| ≤ d + (∫ y, f y ^ 2) / 2 := by
  let g := fun y => f (y+a)
  have hg : ContDiff ℝ 1 g := hf.comp (contDiff_id.add contDiff_const)
  have hs : tsupport g ⊆ U := by
    change tsupport (f ∘ (Homeomorph.addRight a)) ⊆ U
    rw [tsupport_comp_eq_preimage]
    intro x hx
    have hx' : x+a ∈ tsupport f := hx
    simpa using ha _ (ht hx')
  have he := h g hg (hc.comp_homeomorph (Homeomorph.addRight a)) hs (fun _ => h1 _) v w hv hw
  rw [← integral_add_right_eq_self (fun y => fderiv ℝ f y v * inner ℝ (Z (y-a)) w) a,
      ← integral_add_right_eq_self (fun y => f y^2) a]
  simp only [g,fderiv_comp_add_right, add_sub_cancel_right] at he ⊢
  exact he

variable {p : Model.X n → ℝ}

theorem bounded_moll_integrable
    (hz : Measurable Z) (hb : ∀ x, ‖Z x‖ ≤ B)
    (hp : Integrable p volume) (hn : ∀ z, 0 ≤ p z) (r : ℝ) (x : Model.X n) :
    Integrable (fun z => p z • Z (x-r • z)) volume := by
  have hZ : Measurable (fun z : Model.X n => Z (x-r • z)) := by fun_prop
  refine (hp.mul_const B).mono' (hp.1.smul hZ.aestronglyMeasurable) ?_
  exact Eventually.of_forall fun z => by
    rw [norm_smul,Real.norm_of_nonneg (hn z)]
    exact mul_le_mul_of_nonneg_left (hb _) (hn z)

theorem norm_bounded_moll
    (hb : ∀ x, ‖Z x‖ ≤ B)
    (hp : Integrable p volume) (hn : ∀ z, 0 ≤ p z) (hm : ∫ z, p z = 1)
    (r : ℝ) (x : Model.X n) : ‖moll volume p Z r x‖ ≤ B := by
  refine (norm_integral_le_of_norm_le (hp.mul_const B) ?_).trans_eq ?_
  · exact Eventually.of_forall fun z => by
      rw [norm_smul,Real.norm_of_nonneg (hn z)]
      exact mul_le_mul_of_nonneg_left (hb _) (hn z)
  · rw [integral_mul_const,hm,one_mul]

private theorem weak_moll_fubini
    (hz : Measurable Z) (hb : ∀ x, ‖Z x‖ ≤ B)
    (hp : Integrable p volume) (hn : ∀ z, 0 ≤ p z)
    (hf : Integrable f volume) (hw : ‖w‖ ≤ 1) (r : ℝ) :
    (∫ y, f y * inner ℝ (moll volume p Z r y) w) =
      ∫ z, p z * (∫ y, f y * inner ℝ (Z (y-r • z)) w) := by
  let G := fun y z => p z * (f y * inner ℝ (Z (y-r • z)) w)
  have hG : Integrable (Function.uncurry G) (volume.prod volume) := by
    have hZ : Measurable (fun q : Model.X n × Model.X n => Z (q.1-r • q.2)) := by fun_prop
    have hW : Measurable (fun q : Model.X n × Model.X n => inner ℝ (Z (q.1-r • q.2)) w) :=
      (show Continuous (fun z : Model.X n => inner ℝ z w) from
        continuous_id.inner continuous_const).measurable.comp hZ
    have hf' := hf.1.comp_fst (ν := (volume : Measure (Model.X n)))
    have hp' := hp.1.comp_snd (μ := (volume : Measure (Model.X n)))
    refine ((hf.norm.mul_prod hp).mul_const B).mono'
      (hp'.mul (hf'.mul hW.aestronglyMeasurable)) ?_
    refine Eventually.of_forall ?_
    rintro ⟨y,z⟩
    change ‖G y z‖ ≤ ‖f y‖ * p z * B
    unfold G
    rw [norm_mul,norm_mul,Real.norm_of_nonneg (hn z),← mul_assoc,mul_comm (p z)]
    have h := (norm_inner_le_norm (𝕜 := ℝ) (Z (y-r • z)) w).trans
      ((mul_le_of_le_one_right (norm_nonneg _) hw).trans (hb _))
    exact mul_le_mul_of_nonneg_left h (mul_nonneg (norm_nonneg _) (hn z))
  have hleft (y) : f y * inner ℝ (moll volume p Z r y) w = ∫ z, G y z := by
    have hi := bounded_moll_integrable hz hb hp hn r y
    have hh : inner ℝ w (moll volume p Z r y) =
        ∫ z, inner ℝ w (p z • Z (y-r • z)) :=
      ((innerSL ℝ w).integral_comp_comm hi).symm
    rw [real_inner_comm,hh,← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    dsimp only [G]
    rw [real_inner_smul_right,real_inner_comm]
    ring
  simp_rw [hleft]
  rw [integral_integral_swap hG]
  simp only [G,integral_const_mul]

/-- Transfer the entire weak estimate to an average of translates.
The bound is unchanged. In particular there is no inverse power of r. -/
theorem QuadraticWeakTest.moll (h : QuadraticWeakTest U Z d)
    (hz : Measurable Z) (hb : ∀ x, ‖Z x‖ ≤ B)
    (hp : Integrable p volume) (hn : ∀ z, 0 ≤ p z) (hm : ∫ z, p z = 1)
    (ht : ∀ z, p z ≠ 0 → ∀ y ∈ V, y-r • z ∈ U) :
    QuadraticWeakTest V (moll volume p Z r) d := by
  intro f hf hc hs h1 v w hv hw
  have hi : Integrable (fun y => fderiv ℝ f y v) volume :=
    ((hf.continuous_fderiv one_ne_zero).clm_apply continuous_const).integrable_of_hasCompactSupport
      (hc.fderiv_apply ℝ v)
  rw [weak_moll_fubini hz hb hp hn hi hw r,← Real.norm_eq_abs]
  let A := d + (∫ y, f y ^ 2) / 2
  refine (norm_integral_le_of_norm_le (hp.mul_const A) ?_).trans_eq ?_
  · refine Eventually.of_forall ?_
    intro z
    by_cases hpz : p z = 0
    · simp [hpz]
    rw [norm_mul,Real.norm_of_nonneg (hn z),Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (weak_shifted h hf hc hs h1 hv hw (ht z hpz)) (hn z)
  · rw [integral_mul_const,hm,one_mul]


end Crossing.Contact
end
