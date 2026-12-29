module

public import Frontier.HalfChordVolume

@[expose] public section

/-! Select one center by averaging both endpoints. No BV chain rule
or coordinatewise median is used in this argument. -/
open Set Filter MeasureTheory MeasureTheory.Measure Metric
open scoped Topology ENNReal ContDiff Pointwise
noncomputable section
namespace Crossing.Contact

variable {n : ℕ} {V : Set (Model.X n)} {Z : Model.X n → Model.X n} {B R : ℝ}

private theorem mixed_prod_integrable
    (hb : Bornology.IsBounded V) {f : Model.X n × Model.X n → ℝ} (hf : Continuous f) :
    Integrable f ((volume.restrict V).prod (volume.restrict V)) := by
  rw [Measure.prod_restrict]
  exact (hf.continuousOn.integrableOn_compact
    (hb.isCompact_closure.prod hb.isCompact_closure)).mono_set
    (prod_mono subset_closure subset_closure)

private theorem halfChord_pair_integral
    (hm : MeasurableSet V) (hb : Bornology.IsBounded V) (hv : Convex ℝ V)
    (hZ : ContDiff ℝ 1 Z) (hR : 0 ≤ R) (hB : 0 ≤ B)
    (hr : ∀ x ∈ V, ‖x‖ ≤ R) (hz : ∀ x ∈ V, ‖Z x‖ ≤ B) :
    (∫ p, ‖Z p.1-Z p.2‖^2 ∂(volume.restrict V).prod (volume.restrict V)) ≤
      volume.real V * (4 * ((R^2+4*B*R) * (2^n * ∫ x in V, mixedSlope Z x))) := by
  let ν := volume.restrict V
  let A := (R^2+4*B*R) * (2^n * ∫ x in V, mixedSlope Z x)
  let G := fun p : Model.X n × Model.X n => ‖Z p.1-Z p.2‖^2
  let F := fun p : Model.X n × Model.X n => ‖Z (halfChord p.1 p.2 1)-Z p.1‖^2
  have hzc := hZ.continuous
  have hi : Integrable G (ν.prod ν) := mixed_prod_integrable hb (by unfold G; fun_prop)
  have hf : Integrable F (ν.prod ν) := mixed_prod_integrable hb (by unfold F halfChord; fun_prop)
  have hf' : Integrable (fun p => F p.swap) (ν.prod ν) :=
    mixed_prod_integrable hb (by unfold F halfChord; fun_prop)
  have hfin : volume V ≠ ⊤ :=
    ((measure_mono subset_closure).trans_lt hb.isCompact_closure.measure_lt_top).ne
  have h₁ : (∫ p, F p ∂ν.prod ν) ≤ volume.real V * A := by
    rw [integral_prod_symm F hf,← smul_eq_mul,← setIntegral_const]
    exact setIntegral_mono_on hf.integral_prod_right (integrableOn_const hfin) hm
      (fun y hy => halfChord_integrated hm hb hv hZ hR hB hr hz hy)
  have h₂ : (∫ p, F p.swap ∂ν.prod ν) ≤ volume.real V * A := by
    rw [integral_prod _ hf',← smul_eq_mul,← setIntegral_const]
    exact setIntegral_mono_on hf'.integral_prod_left (integrableOn_const hfin) hm
      (fun y hy => halfChord_integrated hm hb hv hZ hR hB hr hz hy)
  have hle (p : Model.X n × Model.X n) : G p ≤ 2 * (F p + F p.swap) := by
    rcases p with ⟨x,y⟩
    have he : halfChord y x 1 = halfChord x y 1 := by unfold halfChord; module
    change ‖Z x-Z y‖^2 ≤ 2 * (‖Z (halfChord x y 1)-Z x‖^2 + ‖Z (halfChord y x 1)-Z y‖^2)
    rw [he]
    let z := Z (halfChord x y 1)
    have htri : ‖Z x-Z y‖ ≤ ‖z-Z x‖+‖z-Z y‖ := by
      rw [norm_sub_rev z (Z x)]
      simpa only [dist_eq_norm] using dist_triangle (Z x) z (Z y)
    have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
    change ‖Z x-Z y‖^2 ≤ 2 * (‖z-Z x‖^2 + ‖z-Z y‖^2)
    linarith only [hsq,sq_nonneg (‖z-Z x‖ - ‖z-Z y‖)]
  have h := integral_mono hi ((hf.add hf').const_mul 2) hle
  simp only [Pi.add_apply] at h
  rw [integral_const_mul,integral_add hf hf'] at h
  change (∫ p, G p ∂ν.prod ν) ≤ volume.real V * (4*A)
  linarith only [h,h₁,h₂]

def mixedPoincareConstant (n : ℕ) (R B : ℝ) : ℝ := 4 * (R^2 + 4*B*R) * 2^n

/-- A bounded smooth field on a convex set admits one center with a
quadratic oscillation bound controlled by the mixed derivative cost. -/
theorem exists_mixed_smooth_center
    (hm : MeasurableSet V) (hb : Bornology.IsBounded V) (hv : Convex ℝ V)
    (hpos : volume V ≠ 0)
    (hZ : ContDiff ℝ 1 Z) (hR : 0 ≤ R) (hB : 0 ≤ B)
    (hr : ∀ x ∈ V, ‖x‖ ≤ R) (hz : ∀ x ∈ V, ‖Z x‖ ≤ B) :
    ∃ u : Model.X n, ‖u‖ ≤ B ∧
      (∫ x in V, ‖Z x-u‖^2) ≤ mixedPoincareConstant n R B * ∫ x in V, mixedSlope Z x := by
  let G := fun p : Model.X n × Model.X n => ‖Z p.1-Z p.2‖^2
  have hzc := hZ.continuous
  have hi : Integrable G ((volume.restrict V).prod (volume.restrict V)) :=
    mixed_prod_integrable hb (by unfold G; fun_prop)
  have hfin : volume V ≠ ⊤ :=
    ((measure_mono subset_closure).trans_lt hb.isCompact_closure.measure_lt_top).ne
  obtain ⟨y,hy,hle⟩ := exists_le_setAverage hpos hfin hi.integral_prod_right
  refine ⟨Z y,hz y hy,hle.trans ?_⟩
  rw [setAverage_eq,smul_eq_mul,← integral_prod_symm G hi]
  have hvol : 0 < volume.real V := ENNReal.toReal_pos hpos hfin
  rw [inv_mul_le_iff₀ hvol]
  refine (halfChord_pair_integral hm hb hv hZ hR hB hr hz).trans_eq ?_
  unfold mixedPoincareConstant
  ring


end Crossing.Contact
end
