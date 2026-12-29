module

public import Frontier.Model
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Topology.Order.Compact
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Ball intersections and outer shell selection for measurable sets.
The radius distribution is continuous even for a set of infinite volume.
For finite volume one radius beyond any threshold controls every sufficiently
small right increment, by a maximum of a tilted distribution function. -/
open Set Filter Metric MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {E : Set (Model.X n)}

private theorem shell_volumeReal_eq (hE : MeasurableSet E) (q : Model.X n)
    {s t : ℝ} (hst : s ≤ t) :
    volume.real (E ∩ (closedBall q t \ closedBall q s)) =
      volume.real (E ∩ closedBall q t) - volume.real (E ∩ closedBall q s) := by
  have hsub : E ∩ closedBall q s ⊆ E ∩ closedBall q t :=
    inter_subset_inter_right E (closedBall_subset_closedBall hst)
  have he : E ∩ (closedBall q t \ closedBall q s) =
      (E ∩ closedBall q t) \ (E ∩ closedBall q s) := by
    ext x
    exact ⟨fun h => ⟨⟨h.1,h.2.1⟩, fun k => h.2.2 k.2⟩,
      fun h => ⟨h.1.1,h.1.2,fun k => h.2 ⟨h.1.1,k⟩⟩⟩
  rw [he, measureReal_sdiff hsub (hE.inter measurableSet_closedBall)
    ((measure_mono inter_subset_right).trans_lt measure_closedBall_lt_top).ne]

/-- No global volume bound on E, so this applies also to the complement
of a finite-volume set. The domain includes radius zero and negative radii. -/
theorem continuous_volumeReal_inter_closedBall (hn : 1 ≤ n) (hE : MeasurableSet E)
    (q : Model.X n) : Continuous (fun r : ℝ => volume.real (E ∩ closedBall q r)) := by
  let F := fun r : ℝ => volume.real (E ∩ closedBall q r)
  let V := fun r : ℝ => volume.real (closedBall q r)
  have hv : Continuous V := by
    have he : V = fun r => max r 0 ^ n * volume.real (closedBall (0 : Model.X n) 1) := by
      funext r
      unfold V
      rcases le_or_gt 0 r with hr|hr
      · rw [Measure.addHaar_real_closedBall' volume q hr, max_eq_left hr]
        simp [Model.X]
      · have he' : closedBall q r = ∅ := by
          apply eq_empty_of_forall_notMem
          exact fun x hx => (not_le.mpr hr) (dist_nonneg.trans (mem_closedBall.mp hx))
        rw [he', measureReal_empty, max_eq_right hr.le, zero_pow (by omega : n ≠ 0), zero_mul]
    rw [he]
    exact ((continuous_id.max continuous_const).pow n).mul continuous_const
  have hle (s t : ℝ) (hst : s ≤ t) : dist (F t) (F s) ≤ dist (V t) (V s) := by
    have hsub := closedBall_subset_closedBall (x := q) hst
    rw [Real.dist_eq, Real.dist_eq]
    unfold F V
    rw [← shell_volumeReal_eq hE q hst, ← measureReal_sdiff hsub measurableSet_closedBall
      measure_closedBall_lt_top.ne, abs_of_nonneg measureReal_nonneg,
      abs_of_nonneg measureReal_nonneg]
    exact measureReal_mono inter_subset_right
      ((measure_mono sdiff_subset).trans_lt measure_closedBall_lt_top).ne
  apply continuous_iff_continuousAt.mpr
  intro r
  refine tendsto_iff_dist_tendsto_zero.mpr ?_
  refine squeeze_zero (fun _ => dist_nonneg) ?_
    (tendsto_iff_dist_tendsto_zero.mp (hv.tendsto r))
  intro t
  rcases le_total r t with h|h
  · exact hle r t h
  · rw [dist_comm, dist_comm (V t)]
    exact hle t r h

/-- Choose one radius first. The width may then be chosen separately for
each perimeter test. There is no regularity or perimeter assumption on E. -/
theorem exists_small_ball_shell (hn : 1 ≤ n) (hE : MeasurableSet E)
    (hfin : volume E < ⊤) {η : ℝ} (hη : 0 < η) (T : ℝ) (q : Model.X n) :
    ∃ R h₀ : ℝ, T < R ∧ 0 < R ∧ 0 < h₀ ∧
      ∀ h : ℝ, 0 < h → h ≤ h₀ →
        volume.real (E ∩ (closedBall q (R + h) \ closedBall q R)) ≤ η * h := by
  let a := max T 0 + 1
  let b := a + (volume.real E + 1) / η
  let F := fun s : ℝ => volume.real (E ∩ closedBall q s)
  have ha : T < a := lt_of_le_of_lt (le_max_left _ _) (lt_add_one _)
  have ha' : 0 < a := lt_of_le_of_lt (le_max_right _ _) (lt_add_one _)
  have hv : 0 ≤ volume.real E := measureReal_nonneg
  have hab : a < b := lt_add_of_pos_right _ (div_pos (by linarith) hη)
  have hF : Continuous (fun s => F s - η * s) :=
    (continuous_volumeReal_inter_closedBall hn hE q).sub (continuous_const.mul continuous_id)
  have hmem : a ∈ Icc a b := ⟨le_rfl,hab.le⟩
  obtain ⟨R,hR,hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨a,hmem⟩ hF.continuousOn
  have hlt : R < b := by
    apply lt_of_le_of_ne hR.2
    intro he
    have hm : F a - η * a ≤ F R - η * R := hmax hmem
    have h0 : 0 ≤ F a := measureReal_nonneg
    have h1 : F R ≤ volume.real E := measureReal_mono inter_subset_left hfin.ne
    have heq : η * R = η * a + (volume.real E + 1) := by
      rw [he]
      unfold b
      rw [mul_add, mul_div_cancel₀ _ hη.ne']
    linarith only [hm,h0,h1,heq]
  refine ⟨R,b-R,ha.trans_le hR.1,ha'.trans_le hR.1,sub_pos.mpr hlt,?_⟩
  intro h hh hsmall
  have hr : R ≤ R + h := le_add_of_nonneg_right hh.le
  have hmem' : R + h ∈ Icc a b := ⟨hR.1.trans hr,by linarith only [hsmall]⟩
  have hm : F (R+h) - η * (R+h) ≤ F R - η * R := hmax hmem'
  rw [shell_volumeReal_eq hE q hr]
  change F (R+h) - F R ≤ η * h
  rw [mul_add] at hm
  linarith only [hm]

end Crossing.Contact
end
