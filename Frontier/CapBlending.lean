module

public import Frontier.PerimeterTest
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.InnerProductSpace.Calculus

@[expose] public section
open Set Filter MeasureTheory
open scoped Topology ContDiff
noncomputable section
namespace Crossing.Contact

private def halfSquare (s : ℝ) := (max s 0)^2

private theorem halfSquare_hd (s : ℝ) :
    HasDerivAt halfSquare (2 * max s 0) s := by
  rcases lt_trichotomy s 0 with hs|rfl|hs
  · rw [max_eq_right hs.le, mul_zero]
    apply (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds hs] with x hx
    simp [halfSquare, max_eq_right (le_of_lt hx)]
  · simp only [max_self, mul_zero]
    have hl : HasDerivWithinAt halfSquare 0 (Iic 0) 0 := by
      refine (hasDerivAt_const (0 : ℝ) (0 : ℝ)).hasDerivWithinAt.congr ?_ ?_
      · intro x hx
        simp [halfSquare, max_eq_right (mem_Iic.mp hx)]
      · simp [halfSquare]
    have hr : HasDerivWithinAt halfSquare 0 (Ici 0) 0 := by
      have h : HasDerivAt (fun x : ℝ => x^2) 0 0 := by
        simpa using! (hasDerivAt_id' (0 : ℝ)).pow 2
      refine h.hasDerivWithinAt.congr ?_ ?_
      · intro x hx
        simp [halfSquare, max_eq_left (mem_Ici.mp hx)]
      · simp [halfSquare]
    exact (hl.union hr).hasDerivAt (by rw [Iic_union_Ici]; exact univ_mem)
  · rw [max_eq_left hs.le]
    have h : HasDerivAt (fun x : ℝ => x^2) (2 * s) s := by
      simpa using! (hasDerivAt_id' s).pow 2
    apply h.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hs] with x hx
    simp [halfSquare, max_eq_left (le_of_lt hx)]

private def capSpline (s : ℝ) :=
  2 * halfSquare s - 4 * halfSquare (s - 1/2) + 2 * halfSquare (s - 1)

private def capSlope (s : ℝ) :=
  4 * max s 0 - 8 * max (s - 1/2) 0 + 4 * max (s - 1) 0

private theorem capSpline_hd (s : ℝ) :
    HasDerivAt capSpline (capSlope s) s := by
  have h (a : ℝ) := (halfSquare_hd (s-a)).comp s ((hasDerivAt_id' s).sub_const a)
  have hd := (((halfSquare_hd s).const_mul 2).sub ((h (1/2)).const_mul 4)).add
    ((h 1).const_mul 2)
  unfold capSpline capSlope
  convert hd using 1
  · rfl
  · ring

private theorem capSpline_spec (s : ℝ) :
    capSpline s ∈ Icc (0 : ℝ) 1 ∧ capSlope s ∈ Icc (0 : ℝ) 2 ∧
    (s ≤ 0 → capSpline s = 0 ∧ capSlope s = 0) ∧
    (1 ≤ s → capSpline s = 1 ∧ capSlope s = 0) := by
  simp only [capSpline, capSlope, halfSquare, mem_Icc]
  by_cases h : s ≤ 0
  · rw [max_eq_right h, max_eq_right (show s-1/2 ≤ 0 by linarith),
      max_eq_right (show s-1 ≤ 0 by linarith)]
    norm_num
    linarith
  by_cases k : 1 ≤ s
  · rw [max_eq_left (show 0 ≤ s by linarith), max_eq_left (show 0 ≤ s-1/2 by linarith),
      max_eq_left (show 0 ≤ s-1 by linarith)]
    constructor
    · constructor <;> nlinarith
    constructor
    · constructor <;> linarith
    constructor
    · exact fun hs => (h hs).elim
    · intro _
      constructor <;> ring
  rw [max_eq_left (show 0 ≤ s by linarith), max_eq_right (show s-1 ≤ 0 by linarith)]
  by_cases j : s ≤ 1/2
  · rw [max_eq_right (show s-1/2 ≤ 0 by linarith)]
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,fun hs => (h hs).elim,fun hs => (k hs).elim⟩ <;>
      nlinarith [mul_nonneg (show 0 ≤ s by linarith) (show 0 ≤ 1/2-s by linarith)]
  · rw [max_eq_left (show 0 ≤ s-1/2 by linarith)]
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,fun hs => (h hs).elim,fun hs => (k hs).elim⟩ <;>
      nlinarith [sq_nonneg (s - 1), mul_nonneg (show 0 ≤ s-1/2 by linarith)
        (show 0 ≤ 1-s by linarith)]

/-- A piecewise quadratic C¹ cutoff. The derivative is the tent
function, hence the sharp Lipschitz bound for this construction. -/
theorem exists_capCutoff {δ : ℝ} (hδ : 0 < δ) :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ 1 ψ ∧ (∀ t, ψ t ∈ Icc 0 1) ∧
      (∀ t, deriv ψ t ∈ Icc 0 (2 / δ)) ∧
      (∀ t, t ≤ 0 → ψ t = 0 ∧ deriv ψ t = 0) ∧
      (∀ t, δ ≤ t → ψ t = 1 ∧ deriv ψ t = 0) := by
  let ψ := fun t : ℝ => capSpline (t / δ)
  have hd (t : ℝ) : HasDerivAt ψ (capSlope (t/δ) / δ) t := by
    have hh := (capSpline_hd (t/δ)).comp t ((hasDerivAt_id' t).div_const δ)
    simpa only [div_eq_mul_inv, one_mul] using! hh
  have hc : ContDiff ℝ 1 ψ := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun x => (hd x).differentiableAt, ?_⟩
    rw [show deriv ψ = fun t => capSlope (t/δ) / δ from funext fun t => (hd t).deriv]
    unfold capSlope
    fun_prop
  refine ⟨ψ,hc,fun t => (capSpline_spec _).1,?_,?_,?_⟩
  · intro t
    rw [(hd t).deriv]
    obtain ⟨hl,hu⟩ := (capSpline_spec (t/δ)).2.1
    exact ⟨div_nonneg hl hδ.le, div_le_div_of_nonneg_right hu hδ.le⟩
  · intro t ht
    obtain ⟨h,h'⟩ := (capSpline_spec (t/δ)).2.2.1 (div_nonpos_of_nonpos_of_nonneg ht hδ.le)
    exact ⟨h,by rw [(hd t).deriv,h',zero_div]⟩
  · intro t ht
    obtain ⟨h,h'⟩ := (capSpline_spec (t/δ)).2.2.2 ((one_le_div hδ).mpr ht)
    exact ⟨h,by rw [(hd t).deriv,h',zero_div]⟩

variable {n : ℕ} {Y Z : Model.X n → Model.X n} {ψ : ℝ → ℝ}

/-- Convex blending at the affine coordinate along a cap. -/
def capBlend (Y Z : Model.X n → Model.X n) (u : Model.X n) (b : ℝ)
    (ψ : ℝ → ℝ) (x : Model.X n) : Model.X n :=
  (1 - ψ (inner ℝ u x - b)) • Y x + ψ (inner ℝ u x - b) • Z x

theorem test_capBlend (hy : Model.test Y univ) (hz : Model.test Z univ)
    (u : Model.X n) (b : ℝ) (hp : ContDiff ℝ 1 ψ) (hr : ∀ t, ψ t ∈ Icc 0 1) :
    Model.test (capBlend Y Z u b ψ) univ := by
  let w := fun x : Model.X n => inner ℝ u x - b
  have hw : ContDiff ℝ 1 w := (innerSL ℝ u).contDiff.sub contDiff_const
  have hc := hp.comp hw
  refine ⟨((contDiff_const.sub hc).smul hy.1).add (hc.smul hz.1),
    (hy.2.1.smul_left (f := fun x => 1 - ψ (w x))).add (hz.2.1.smul_left (f := ψ ∘ w)), subset_univ _, ?_⟩
  intro x
  obtain ⟨hp0,hp1⟩ := hr (w x)
  have hn := sub_nonneg.mpr hp1
  change ‖(1 - ψ (w x)) • Y x + ψ (w x) • Z x‖ ≤ 1
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hn, abs_of_nonneg hp0]
  exact (add_le_add (mul_le_of_le_one_right hn (hy.2.2.2 x))
    (mul_le_of_le_one_right hp0 (hz.2.2.2 x))).trans_eq (sub_add_cancel 1 _)

/-- The normal component of Z-Y is the only derivative correction. -/
theorem divField_capBlend (hy : ContDiff ℝ 1 Y) (hz : ContDiff ℝ 1 Z)
    (u : Model.X n) (b : ℝ) (hp : ContDiff ℝ 1 ψ) (x : Model.X n) :
    Model.divField (capBlend Y Z u b ψ) x =
      (1 - ψ (inner ℝ u x - b)) * Model.divField Y x +
      ψ (inner ℝ u x - b) * Model.divField Z x +
      deriv ψ (inner ℝ u x - b) * inner ℝ u (Z x - Y x) := by
  let w := fun y : Model.X n => inner ℝ u y - b
  have hw : HasFDerivAt w (innerSL ℝ u) x :=
    ((innerSL ℝ u).hasFDerivAt (x := x)).sub_const b
  have hh := ((hp.differentiable (by simp)) (w x)).hasDerivAt.comp_hasFDerivAt x hw
  have h := ((hh.const_sub 1).smul ((hy.differentiable (by simp)) x).hasFDerivAt).add
    (hh.smul ((hz.differentiable (by simp)) x).hasFDerivAt)
  have he : capBlend Y Z u b ψ =
      (fun y => 1 - (ψ ∘ w) y) • Y + (ψ ∘ w) • Z := rfl
  unfold Model.divField
  rw [he, h.fderiv, PiLp.inner_apply u (Z x - Y x)]
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [add_apply, ContinuousLinearMap.smulRight_apply,
    smul_apply, neg_apply,
    Function.comp_apply, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
    innerSL_apply_apply, EuclideanSpace.inner_single_right, smul_eq_mul, w]
  simp
  ring

/-- Quantitative divergence control for the lower side, transition
strip and upper side, with a single admissible C¹ field. The hypotheses
on Z apply only when evaluating the estimate inside the open cap. -/
theorem exists_capBlend_estimate (hy : Model.test Y univ) (hz : Model.test Z univ)
    {u : Model.X n} (hu : ‖u‖ = 1) (b : ℝ) {δ : ℝ} (hδ : 0 < δ)
    {D α M : ℝ} (hD : 1 ≤ D) (hα : 0 ≤ α) (hM : 0 ≤ M) :
    ∃ W : Model.X n → Model.X n, Model.test W univ ∧
      (∀ x, inner ℝ u x - b ≤ 0 → Model.divField W x = Model.divField Y x) ∧
      (∀ x, δ ≤ inner ℝ u x - b → Model.divField W x = Model.divField Z x) ∧
      (∀ x, -M ≤ Model.divField Y x → Model.divField Z x = α / D →
        inner ℝ u (Z x) = D⁻¹ →
        α / D - (M + α + 2 / δ * (1 - D⁻¹)) ≤ Model.divField W x) := by
  obtain ⟨ψ,hp,hr,hd,hl,ht⟩ := exists_capCutoff hδ
  have hw := divField_capBlend hy.1 hz.1 u b hp
  refine ⟨_,test_capBlend hy hz u b hp hr,?_,?_,?_⟩
  · intro x hx
    obtain ⟨e,f⟩ := hl _ hx
    simp [hw x,e,f]
  · intro x hx
    obtain ⟨e,f⟩ := ht _ hx
    simp [hw x,e,f]
  · intro x hx hx' hx''
    rw [hw x,hx',inner_sub_right,hx'']
    have hu' : inner ℝ u (Y x) ≤ 1 := by
      simpa only [hu,one_mul] using
        (real_inner_le_norm u (Y x)).trans (mul_le_mul_of_nonneg_left (hy.2.2.2 x) (norm_nonneg _))
    have hdi : D⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hD
    have hdd : 0 < D := zero_lt_one.trans_le hD
    have ha := div_le_self hα hD
    obtain ⟨hp0,hp1⟩ := hr (inner ℝ u x - b)
    obtain ⟨hd0,hd1⟩ := hd (inner ℝ u x - b)
    have h1 := mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr hp1)
    have h2 := mul_nonneg hp0 (div_nonneg hα hdd.le)
    have h3 := mul_le_mul_of_nonneg_left (sub_le_sub_left hu' D⁻¹) hd0
    have h4 := mul_le_mul_of_nonneg_right hd1 (sub_nonneg.mpr hdi)
    linarith only [h1,h2,h3,h4,ha,mul_nonneg hp0 hM]

end Crossing.Contact
end
