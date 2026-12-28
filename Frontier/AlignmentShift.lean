import Frontier.AlignedCost
import Frontier.TruncatedMinimum
import Frontier.BVLoss
import Frontier.LevelBounds

/-! Paper I 10.1 and 11.1. Comparison of two translations for the same
displacement graph, and a uniform bound for the change of reference set. -/
open Set Filter MeasureTheory Metric
open scoped Topology ENNReal
noncomputable section
namespace Crossing.Contact.Alignment
variable {n : ℕ} {K E : Set (Model.X n)} {Y : Model.X n → Model.X n}
    {p : Model.X n} {r : ℝ}

def shift (K : Set (Model.X n)) (u : Model.X n) : Set (Model.X n) :=
  (fun y => y-u) ⁻¹' K

def gap (u t : Model.X n) : ℝ := min 1 ‖u-t‖

def cost (K : Set (Model.X n)) (Y : Model.X n → Model.X n) (u : Model.X n) : ℝ :=
  ∫ x in K, min 1 (‖Y x - x - u‖ ^ 2)

def mass (K E : Set (Model.X n)) (u : Model.X n) : ℝ :=
  volume.real (symmDiff E (shift K u))

def factor (n : ℕ) (v r : ℝ) : ℝ := 2 * (v + v * n / (r/2))

theorem gap_nonneg (u t : Model.X n) : 0 ≤ gap u t :=
  le_min zero_le_one (norm_nonneg _)

theorem gap_comm (u t : Model.X n) : gap u t = gap t u := by
  unfold gap
  rw [norm_sub_rev]

theorem gap_sq_le_one (u t : Model.X n) : gap u t ^ 2 ≤ 1 := by
  simpa using pow_le_pow_left₀ (gap_nonneg u t) (show gap u t ≤ 1 from min_le_left _ _) 2

theorem shift_measurable (hk : MeasurableSet K) (u : Model.X n) :
    MeasurableSet (shift K u) := (measurable_id.sub measurable_const) hk

theorem shift_volume (hk : MeasurableSet K) (u : Model.X n) :
    volume (shift K u) = volume K := by
  simpa only [shift, sub_eq_add_neg] using
    (measurePreserving_add_right (volume : Measure (Model.X n)) (-u)).measure_preimage
      hk.nullMeasurableSet

theorem cost_nonneg (K : Set (Model.X n)) (Y : Model.X n → Model.X n) (u : Model.X n) :
    0 ≤ cost K Y u := integral_nonneg fun _ => le_min zero_le_one (sq_nonneg _)

theorem cost_minimum (hf : volume K ≠ ⊤) (hy : AEMeasurable Y (volume.restrict K)) :
    ∃ u, ∀ z, cost K Y u ≤ cost K Y z := by
  let _ : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.mpr hf
  exact exists_truncated_shift (hy.sub aemeasurable_id).aestronglyMeasurable

/-- Both costs must be computed from the same graph. -/
theorem two_costs (hf : volume K ≠ ⊤) (hy : AEMeasurable Y (volume.restrict K))
    (u t : Model.X n) :
    volume.real K * gap u t ^ 2 ≤ 2 * (cost K Y u + cost K Y t) := by
  have hi := trunc_displacement_integrable hf hy u
  have hj := trunc_displacement_integrable hf hy t
  unfold cost
  rw [← integral_add hi hj, ← integral_const_mul, ← smul_eq_mul, ← setIntegral_const]
  apply integral_mono (integrableOn_const (C := gap u t ^ 2) hf)
    ((Integrable.add hi hj).const_mul (2 : ℝ))
  intro x
  change gap u t ^ 2 ≤ 2 * (min 1 (‖Y x - x - u‖^2) + min 1 (‖Y x - x - t‖^2))
  have h := gap_sq_le_one u t
  by_cases h₁ : ‖Y x - x - u‖^2 ≤ 1
  · rw [min_eq_right h₁]
    by_cases h₂ : ‖Y x - x - t‖^2 ≤ 1
    · rw [min_eq_right h₂]
      have hg : gap u t ≤ ‖Y x - x - u‖ + ‖Y x - x - t‖ := by
        refine (min_le_right _ _).trans ?_
        simpa only [sub_sub_sub_cancel_left, norm_sub_rev t u] using
          norm_sub_le (Y x - x - u) (Y x - x - t)
      nlinarith only [pow_le_pow_left₀ (gap_nonneg u t) hg 2,
        sq_nonneg (‖Y x - x - u‖ - ‖Y x - x - t‖)]
    · rw [min_eq_left (le_of_not_ge h₂)]
      linarith [sq_nonneg ‖Y x - x - u‖]
  · rw [min_eq_left (le_of_not_ge h₁)]
    linarith [show 0 ≤ min 1 (‖Y x - x - t‖^2) from le_min zero_le_one (sq_nonneg _)]

/-- BV gives the linear rate for small shifts. For large shifts use the
full volume; the constant depends only on volume, dimension and inradius. -/
theorem reference_mass (hk : Model.body K) (hr : 0 < r) (hb : closedBall p r ⊆ K)
    (u t : Model.X n) :
    volume.real (symmDiff (shift K t) (shift K u)) ≤
      factor n (volume.real K) r * gap u t := by
  have hm := hk.1.measurableSet
  have hf : volume K ≠ ⊤ := hk.1.measure_ne_top
  have ht := shift_measurable hm t
  have hu := shift_measurable hm u
  have htf := (shift_volume hm t).trans_ne hf
  have huf := (shift_volume hm u).trans_ne hf
  have heq : volume.real (symmDiff (shift K t) (shift K u)) =
      2 * volume.real (shift K t \ shift K u) := by
    rw [measureReal_symmDiff_eq ht hu htf huf]
    have h₁ := measureReal_inter_add_sdiff hu htf
    have h₂ := measureReal_inter_add_sdiff ht huf
    rw [inter_comm,show volume.real (shift K u) = volume.real (shift K t) from
      congrArg ENNReal.toReal ((shift_volume hm u).trans (shift_volume hm t).symm)] at h₂
    linarith only [h₁,h₂]
  rw [heq]
  unfold factor gap
  have hv : 0 ≤ volume.real K := measureReal_nonneg
  by_cases h : 1 ≤ ‖u-t‖
  · rw [min_eq_left h, mul_one]
    have hm' := (measureReal_mono (s₁ := shift K t \ shift K u) sdiff_subset htf).trans_eq
      (show volume.real (shift K t) = volume.real K from congrArg ENNReal.toReal (shift_volume hm t))
    linarith [show 0 ≤ volume.real K * n / (r/2) by positivity]
  rw [min_eq_right (le_of_not_ge h)]
  by_cases he : u = t
  · simp [he]
  have hd : 0 < ‖u-t‖ := norm_pos_iff.mpr (sub_ne_zero.mpr he)
  have hdir : ‖‖u-t‖⁻¹ • (u-t)‖ ≤ 1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hd,inv_mul_cancel₀ hd.ne']
  have hL := bv_loss hf ⟨hm,body_perimeter_lt_top hk⟩ _ hdir _ hd
  rw [smul_inv_smul₀ hd.ne'] at hL
  have hdif : shift K t \ shift K u = shift (K \ shift K (u-t)) t := by
    ext y
    simp only [shift,Set.mem_sdiff,Set.mem_preimage,sub_sub_sub_cancel_right]
  rw [hdif, measureReal_def, shift_volume (hm.diff (shift_measurable hm (u-t)))]
  have hP : (Model.perimeter K).toReal ≤ volume.real K * n / (r/2) :=
    perimeter_bound_inball hk hr hb
  have hle := hL.trans (mul_le_mul_of_nonneg_left hP hd.le)
  change volume.real (K \ shift K (u-t)) ≤ _ at hle
  change 2 * volume.real (K \ shift K (u-t)) ≤ _
  linarith only [hle,mul_nonneg hd.le hv]

theorem mass_le (hk : Model.body K) (hr : 0 < r) (hb : closedBall p r ⊆ K)
    (he : volume E ≠ ⊤) (u t : Model.X n) :
    mass K E u ≤ mass K E t + factor n (volume.real K) r * gap u t := by
  have htf := (shift_volume hk.1.measurableSet t).trans_ne hk.1.measure_ne_top
  exact (measureReal_symmDiff_le (μ := volume) (s := E) (t := shift K t)
    (shift K u) he htf).trans (add_le_add le_rfl (reference_mass hk hr hb u t))

end Crossing.Contact.Alignment
