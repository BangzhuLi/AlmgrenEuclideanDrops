module

public import Frontier.WeakMoll
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section
open Set MeasureTheory MeasureTheory.Measure Filter Metric
open scoped Topology ENNReal ContDiff
noncomputable section
namespace Crossing.Contact


variable {n : ℕ} {E U V : Set (Model.X n)} {Z : Model.X n → Model.X n}
    {e f : Model.X n → ℝ} {b d D B r : ℝ} {v w : Model.X n}


/-- A differentiable bounded saturation of a scalar entry of the
derivative. Both signs are treated by the same test. -/
def weakSaturation (t : ℝ) := t / Real.sqrt (1+t^2)

theorem weakSaturation_bounds (t : ℝ) :
    |weakSaturation t| ≤ 1 ∧ (weakSaturation t)^2 ≤ weakSaturation t * t ∧
      min (t^2) |t| ≤ 2 * (weakSaturation t * t) := by
  let r := Real.sqrt (1+t^2)
  have hr : 0 < r := by unfold r; positivity
  have hsq : r^2 = 1+t^2 := Real.sq_sqrt (by positivity)
  have h₁ : 1 ≤ r := by nlinarith [sq_nonneg t]
  have h₂ : |t| ≤ r := by nlinarith [sq_abs t]
  change |t/r| ≤ 1 ∧ (t/r)^2 ≤ t/r * t ∧ min (t^2) |t| ≤ 2*(t/r * t)
  rw [abs_div,abs_of_pos hr,div_mul_eq_mul_div,← sq]
  refine ⟨(div_le_iff₀ hr).mpr (by linarith),?_,?_⟩
  · rw [div_pow]
    exact div_le_div_of_nonneg_left (sq_nonneg _) hr (by nlinarith)
  · rw [← mul_div_assoc, le_div_iff₀ hr]
    rcases le_total |t| 1 with h | h
    · have hs : t^2 ≤ 1 := by nlinarith [sq_abs t,abs_nonneg t]
      have hr' : r ≤ 2 := by nlinarith
      exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hr.le).trans
        (by nlinarith [mul_le_mul_of_nonneg_left hr' (sq_nonneg t)])
    · have hsq' : 1 ≤ t^2 := by nlinarith [sq_abs t]
      have hr' : r ≤ 2*|t| := by nlinarith [sq_abs t]
      exact (mul_le_mul_of_nonneg_right (min_le_right _ _) hr.le).trans
        (by nlinarith [mul_le_mul_of_nonneg_left hr' (abs_nonneg t),sq_abs t])

private theorem weak_entry_test (h : QuadraticWeakTest U Z d)
    (hz : ContDiff ℝ 1 Z) (hf : ContDiff ℝ 1 f)
    (hc : HasCompactSupport f) (hs : tsupport f ⊆ U)
    (h1 : ∀ y, |f y| ≤ 1) (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
    Integrable (fun y => f y * inner ℝ (fderiv ℝ Z y v) w) volume ∧
    (∫ y, f y * inner ℝ (fderiv ℝ Z y v) w) ≤ d + (∫ y, f y ^ 2) / 2 := by
  obtain ⟨hi,_,he⟩ := comp_directional_by_parts (E := univ) hf hc
    (by simp) hz contDiff_id v w
  simp only [IntegrableOn,restrict_univ,id_eq,fderiv_id,ContinuousLinearMap.id_apply] at hi he
  refine ⟨hi,?_⟩
  rw [he]
  linarith only [(abs_le.mp (h _ hf hc hs h1 v w hv hw)).1]

/-- A smooth field satisfying the weak inequality has bounded mixed
cost in every fixed unit pair. No derivative of the cutoff appears in
the result. -/
theorem weak_entry_budget (h : QuadraticWeakTest U Z d)
    (hz : ContDiff ℝ 2 Z) {χ : Model.X n → ℝ} (hχ : ContDiff ℝ 1 χ)
    (hc : HasCompactSupport χ) (hs : tsupport χ ⊆ U)
    (h01 : ∀ x, χ x ∈ Icc 0 1) (hV : ∀ x ∈ V, χ x = 1)
    (hb : Bornology.IsBounded V) (hm : MeasurableSet V)
    (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
    (∫ x in V, min ((inner ℝ (fderiv ℝ Z x v) w)^2) |inner ℝ (fderiv ℝ Z x v) w|) ≤ 4*d := by
  let g := fun x => inner ℝ (fderiv ℝ Z x v) w
  let F := fun x => χ x * weakSaturation (g x)
  have hg : ContDiff ℝ 1 g :=
    ((hz.fderiv_right (show 1+1 ≤ (2:WithTop ℕ∞) by norm_num)).clm_apply
      contDiff_const).inner ℝ contDiff_const
  have hF : ContDiff ℝ 1 F :=
    hχ.mul (hg.div ((contDiff_const.add (hg.pow 2)).sqrt (by intro x; positivity))
      (by intro x; positivity))
  have hFc : HasCompactSupport F := hc.mul_right (f' := fun x => weakSaturation (g x))
  have hFs : tsupport F ⊆ U := tsupport_mul_subset_left.trans hs
  have hF1 (x) : |F x| ≤ 1 := by
    unfold F
    rw [abs_mul,abs_of_nonneg (h01 x).1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (h01 x).2).trans
      (weakSaturation_bounds (g x)).1
  have hle (x) : F x ^ 2 ≤ F x * g x := by
    unfold F
    rw [mul_pow,mul_assoc]
    exact mul_le_mul (by nlinarith [(h01 x).1,(h01 x).2])
      (weakSaturation_bounds (g x)).2.1 (sq_nonneg _) (h01 x).1
  obtain ⟨hi,hbound⟩ := weak_entry_test h (hz.of_le (by norm_num)) hF hFc hFs hF1 hv hw
  have hsq : Integrable (fun x => F x^2) volume :=
    (hF.continuous.pow 2).integrable_of_hasCompactSupport (by
      simp_rw [sq]
      exact hFc.mul_right)
  have habs : (∫ x, F x * g x) ≤ 2*d := by
    have hfg : (∫ x, F x^2) ≤ ∫ x, F x * g x := integral_mono hsq hi hle
    change (∫ x, F x * g x) ≤ d + (∫ x, F x^2) / 2 at hbound
    linarith only [hfg,hbound]
  have hcost : IntegrableOn (fun x => min ((g x)^2) |g x|) V volume :=
    (((hg.continuous.pow 2).min hg.continuous.abs).continuousOn.integrableOn_compact
      hb.isCompact_closure).mono_set subset_closure
  have hmain : (∫ x in V, min ((g x)^2) |g x|) ≤ ∫ x in V, 2 * (F x * g x) := by
    refine setIntegral_mono_on hcost ((hi.const_mul 2).integrableOn) hm ?_
    intro x hx
    unfold F
    rw [hV x hx,one_mul]
    exact (weakSaturation_bounds (g x)).2.2
  rw [integral_const_mul] at hmain
  have hpos : 0 ≤ᵐ[volume] fun x => F x * g x :=
    Eventually.of_forall fun x => (sq_nonneg _).trans (hle x)
  refine hmain.trans ?_
  have hh := (setIntegral_le_integral (s := V) hi hpos).trans habs
  linarith only [hh]


end Crossing.Contact
end
