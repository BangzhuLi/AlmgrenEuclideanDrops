import Mathlib.MeasureTheory.Measure.Hausdorff

/-! Power growth on small closed balls gives absolute continuity with respect to
Hausdorff measure. Neither the common-radius strata nor the tested sets need to
be measurable. The argument also covers exponent zero and singleton sets. -/

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal

namespace LiMath.Measure.BallHausdorff

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {d : ℕ}

/-- The growth bound is imposed only at centres in S. We compare the original
measure on balls, then restrict the set being measured. -/
theorem measure_inter_le_hausdorff_of_closedBall_bound
    {S : Set X} {C ρ : ℝ} (hC : 0 < C) (hρ : 0 < ρ)
    (h : ∀ x ∈ S, ∀ r : ℝ, 0 < r → r < ρ → μ.real (closedBall x r) ≤ C * r ^ d)
    (T : Set X) :
    μ (T ∩ S) ≤ ENNReal.ofReal C * Measure.hausdorffMeasure (d : ℝ) T := by
  have hc := (ENNReal.ofReal_pos.mpr hC).ne'
  have major : (ENNReal.ofReal C)⁻¹ • μ.restrict S ≤ Measure.hausdorffMeasure (d : ℝ) := by
    refine Measure.le_hausdorffMeasure _ _ (ENNReal.ofReal (ρ / 2))
      (ENNReal.ofReal_pos.mpr (half_pos hρ)) ?_
    intro t ht
    rw [Measure.smul_apply, smul_eq_mul, ENNReal.inv_mul_le_iff hc ENNReal.ofReal_ne_top,
      ENNReal.rpow_natCast]
    refine (measure_mono (μ := μ.restrict S) (subset_closure (s := t))).trans ?_
    rw [Measure.restrict_apply isClosed_closure.measurableSet]
    rcases (closure t ∩ S).eq_empty_or_nonempty with he | ⟨x, hx, hs⟩
    · simp [he]
    have hfin := (lt_of_le_of_lt ht ENNReal.ofReal_lt_top).ne
    have hb := isBounded_iff_ediam_ne_top.mpr hfin
    have hd : diam t < ρ := by
      change (ediam t).toReal < ρ
      refine lt_of_le_of_lt (ENNReal.toReal_mono ENNReal.ofReal_ne_top ht) ?_
      rw [ENNReal.toReal_ofReal (half_pos hρ).le]
      exact half_lt_self hρ
    have hg : (μ (closure t ∩ S)).toReal ≤ C * diam t ^ d := by
      have hlim : Tendsto (fun r : ℝ => C * r ^ d) (𝓝[>] (diam t)) (𝓝 (C * diam t ^ d)) :=
        tendsto_const_nhds.mul ((tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).pow d)
      refine ge_of_tendsto hlim ?_
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hd)]
        with r hr hr'
      have hdr : diam t < r := hr
      have sub : closure t ∩ S ⊆ closedBall x r := by
        intro y hy
        have hxy := dist_le_diam_of_mem hb.closure hy.1 hx
        rw [diam_closure] at hxy
        exact mem_closedBall.mpr (hxy.trans hdr.le)
      exact (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono sub)).trans
        (h x hs r (diam_nonneg.trans_lt hdr) hr')
    have hh := ENNReal.ofReal_le_ofReal hg
    rw [ENNReal.ofReal_toReal (measure_ne_top μ _), ENNReal.ofReal_mul hC.le,
      ENNReal.ofReal_pow diam_nonneg] at hh
    change μ (closure t ∩ S) ≤ ENNReal.ofReal C * ENNReal.ofReal (ediam t).toReal ^ d at hh
    rwa [ENNReal.ofReal_toReal hfin] at hh
  refine (Measure.le_restrict_apply S T).trans ?_
  apply (ENNReal.inv_mul_le_iff hc ENNReal.ofReal_ne_top).mp
  simpa only [Measure.smul_apply, smul_eq_mul] using major T

/-- Finite upper power growth almost everywhere, with both coefficient and
cutoff depending on the centre, suffices for absolute continuity. -/
theorem absolutelyContinuous_hausdorff_of_ae_closedBall_bound
    (hμ : ∀ᵐ x ∂μ, ∃ C : ℝ, 0 < C ∧ ∀ᶠ r in 𝓝[>] (0 : ℝ),
      μ.real (closedBall x r) ≤ C * r ^ d) :
    μ ≪ Measure.hausdorffMeasure (d : ℝ) := by
  intro T hT
  let S (k m : ℕ) : Set X := {x | ∀ r : ℝ, 0 < r → r < 1 / ((m : ℝ) + 1) →
    μ.real (closedBall x r) ≤ ((k : ℝ) + 1) * r ^ d}
  have hsub : T ≤ᵐ[μ] ⋃ k : ℕ, ⋃ m : ℕ, T ∩ S k m := by
    filter_upwards [hμ] with x hx
    intro hxT
    obtain ⟨C, _, h⟩ := hx
    obtain ⟨ρ, hρ, hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (show 0 < ρ from hρ)
    obtain ⟨k, hk⟩ := exists_nat_gt C
    refine mem_iUnion.mpr ⟨k, mem_iUnion.mpr ⟨m, hxT, ?_⟩⟩
    intro r hr hr'
    have hC : C ≤ (k : ℝ) + 1 := hk.le.trans (le_add_of_nonneg_right zero_le_one)
    exact (hs (show r ∈ Ioo 0 ρ from ⟨hr, hr'.trans hm⟩)).trans
      (mul_le_mul_of_nonneg_right hC (pow_nonneg hr.le d))
  refine le_zero_iff.mp ((measure_mono_ae hsub).trans ?_)
  refine le_of_eq (measure_iUnion_null fun k => measure_iUnion_null fun m => ?_)
  have h := measure_inter_le_hausdorff_of_closedBall_bound (μ := μ) (S := S k m) (d := d)
    (C := (k : ℝ) + 1) (ρ := 1 / ((m : ℝ) + 1)) (by positivity) (by positivity) (fun _ hx => hx) T
  simpa [hT] using h

end LiMath.Measure.BallHausdorff
