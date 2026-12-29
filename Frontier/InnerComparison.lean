module

public import Frontier.RepairComparison
public import Frontier.TranslationEquality

@[expose] public section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal Pointwise
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K E F : Set (Model.X n)} {g : Model.X n → ℝ} {a v w r R m : ℝ}

private theorem remove_ratio {p q B : ℝ} (hv : 0 < v) (hw : 0 < w)
    (hle : w ≤ v) (hB : 0 ≤ B)
    (h : p ≤ v / w * q + 2 * B * (v - w)) :
    p ≤ q + (p / v + 2 * B) * (v - w) := by
  have hh := mul_le_mul_of_nonneg_left h hw.le
  rw [mul_add, ← mul_assoc w, mul_div_cancel₀ v hw.ne'] at hh
  have hs := mul_le_mul_of_nonneg_right hle
    (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hB) (sub_nonneg.mpr hle))
  apply le_of_mul_le_mul_left _ hv
  have hi : v * (p / v) = p := mul_div_cancel₀ p hv.ne'
  rw [mul_add, ← mul_assoc, mul_add, hi]
  linarith only [hh,hs]

/-- An arbitrary convex subset need not be closed or Borel.
Its closure agrees with it up to a volume-null set. -/
theorem convex_closure_ae (he : Convex ℝ E) : closure E =ᵐ[volume] E := by
  have h : ∀ᵐ x ∂volume, x ∉ frontier E := by
    rw [ae_iff]
    simpa using he.addHaar_frontier volume
  filter_upwards [h] with x hx
  apply propext
  refine ⟨fun h => interior_subset ?_, fun h => subset_closure h⟩
  by_contra h'
  exact hx ⟨h,h'⟩

/-- Inner perimeter quasi-minimality for all convex subsets. -/
theorem convex_min_inner_bound (hn : 1 ≤ n) (hv : 0 < v) (hg : Model.potential g)
    (hK : Model.convexMin g v K) (hR : 0 ≤ R) (hs : K ⊆ Metric.closedBall 0 R)
    {B : ℝ} (hb : 0 ≤ B) (hB : ∀ x ∈ Metric.closedBall 0 (3 * R), ‖g x‖ ≤ B)
    (he : Convex ℝ E) (hEK : E ⊆ K) :
    Model.perimeter K ≤ Model.perimeter E +
      ENNReal.ofReal ((2 * (Model.perimeter K).toReal / v + 2 * B) * (v - volume.real E)) := by
  have hk := (convex_min_properties hn hv hg hK).1.2.1.2
  by_cases hp : Model.perimeter E = ⊤
  · simp [hp]
  let w := volume.real E
  let p := (Model.perimeter K).toReal
  let q := (Model.perimeter E).toReal
  have hp' : 0 ≤ p := ENNReal.toReal_nonneg
  have hq : 0 ≤ q := ENNReal.toReal_nonneg
  have hle : w ≤ v := by
    have h := measureReal_mono (μ := volume) hEK hK.1.1.measure_lt_top.ne
    rwa [Measure.real, Measure.real, hK.2.1, ENNReal.toReal_ofReal hv.le] at h
  have hdelta := sub_nonneg.mpr hle
  have hc : 0 ≤ 2 * p / v + 2 * B := by positivity
  have hh : p ≤ q + (2 * p / v + 2 * B) * (v-w) := by
    by_cases hw : v / 2 ≤ w
    · have hw' := (half_pos hv).trans_le hw
      have ha := convex_closure_ae he
      have hs' := closure_minimal hEK hK.1.1.isClosed
      have hV : volume (closure E) = ENNReal.ofReal w :=
        (measure_congr ha).trans
          (ENNReal.ofReal_toReal ((measure_mono hEK).trans_lt hK.1.1.measure_lt_top).ne).symm
      have hbody : Model.body (closure E) := by
        refine ⟨hK.1.1.of_isClosed_subset isClosed_closure hs', he.closure, ?_⟩
        by_contra h
        have ht : closure E ⊆ frontier (closure E) :=
          fun x hx => ⟨subset_closure hx,fun hi => h ⟨x,hi⟩⟩
        exact (ENNReal.ofReal_pos.mpr hw').ne' (hV.symm.trans
          (measure_mono_null ht (he.closure.addHaar_frontier volume)))
      have hf : Model.perimeter (closure E) < ⊤ := by
        rw [perimeter_congr_ae ha]
        exact lt_top_iff_ne_top.mpr hp
      have h := repair_perimeter_bound hn hv hg hK hR hs hB hbody hs' hf hV hw hle
      rw [perimeter_congr_ae ha] at h
      exact (remove_ratio hv hw' hle hb h).trans
        (add_le_add le_rfl (mul_le_mul_of_nonneg_right
          (add_le_add (div_le_div_of_nonneg_right (by linarith only [hp'] : p ≤ 2 * p) hv.le)
            le_rfl) hdelta))
    · have hl : p ≤ 2 * p / v * (v-w) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hv]
        nlinarith only [mul_nonneg hp' (sub_nonneg.mpr (not_le.mp hw).le)]
      rw [add_mul]
      linarith only [hl,hq,mul_nonneg (by positivity : 0 ≤ 2 * B) hdelta]
  calc
    Model.perimeter K = ENNReal.ofReal p := (ENNReal.ofReal_toReal hk.ne).symm
    _ ≤ _ := (ENNReal.ofReal_le_ofReal hh).trans_eq (by
      rw [ENNReal.ofReal_add hq (mul_nonneg hc hdelta)]
      unfold q
      rw [ENNReal.ofReal_toReal hp])

/-- R22, proof of Proposition 3. The constant works for every convex
subset, including nonclosed representatives and degenerate subsets. -/
theorem convex_min_inner (hn : 1 ≤ n) (hv : 0 < v) (hg : Model.potential g)
    (hK : Model.convexMin g v K) :
    ∃ C : ℝ, 0 < C ∧ ∀ E ⊆ K, Convex ℝ E →
      Model.perimeter K ≤ Model.perimeter E + ENNReal.ofReal C * volume (K \ E) := by
  obtain ⟨r,hr⟩ := hK.1.1.isBounded.subset_closedBall 0
  let R := max r 1
  have hr' : 0 ≤ R := zero_le_one.trans (le_max_right _ _)
  have hs : K ⊆ Metric.closedBall 0 R :=
    hr.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))
  have hc : Continuous g := continuousOn_univ.mp (hg.1.continuousOn isOpen_univ)
  obtain ⟨B,hB⟩ := (isCompact_closedBall 0 (3 * R)).exists_bound_of_continuousOn
    hc.continuousOn
  let b := max B 1
  have hb : 0 < b := zero_lt_one.trans_le (le_max_right _ _)
  let C := 2 * (Model.perimeter K).toReal / v + 2 * b
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C,hC,?_⟩
  intro E hEK he
  have hf : volume E ≠ ⊤ := ((measure_mono hEK).trans_lt hK.1.1.measure_lt_top).ne
  have hd : volume (K \ E) = ENNReal.ofReal (v - volume.real E) := by
    rw [measure_sdiff hEK (he.nullMeasurableSet volume) hf, hK.2.1, Measure.real,
      ENNReal.ofReal_sub _ ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hf]
  rw [hd, ← ENNReal.ofReal_mul hC.le]
  exact convex_min_inner_bound hn hv hg hK hr' hs hb.le
    (fun x hx => (hB x hx).trans (le_max_left _ _)) he hEK

/-- Existence and the perimeter estimate used before the cap argument. -/
theorem convex_candidate_inner (hn : 1 ≤ n) (hv : 0 < v) (hg : Model.potential g) :
    (∃ K, Model.convexMin g v K) ∧
    ∀ K, Model.convexMin g v K → Model.adm v K ∧ Model.energy g K < ⊤ ∧
      ∃ C : ℝ, 0 < C ∧ ∀ E ⊆ K, Convex ℝ E →
        Model.perimeter K ≤ Model.perimeter E + ENNReal.ofReal C * volume (K \ E) := by
  obtain ⟨K,hK,_⟩ := exists_convex_min hn hv hg
  refine ⟨⟨K,hK⟩, ?_⟩
  intro F hF
  have h := convex_min_properties hn hv hg hF
  exact ⟨h.1,h.2.2.1,convex_min_inner hn hv hg hF⟩

end Crossing.Contact
end
