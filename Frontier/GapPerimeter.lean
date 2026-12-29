module

public import Frontier.GapIdentity
public import Frontier.ConvexMinComparison
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

/-! A uniform target perimeter bound for the first-moment gap. The
independent coupling has zero correlation by source translation balance.
No coercive moment bound on a sequence of targets is needed. -/
open Set MeasureTheory MeasureTheory.Measure
open scoped ENNReal
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K E : Set (Model.X n)} {g : Model.X n → ℝ}
  {v A : ℝ}

/-- Keep both marginals unnormalized. This identifies the particular
coupling needed by the correlation estimate. -/
theorem normalized_product_coupling (hk : IsCompact K) (hp : volume K ≠ 0)
    (hm : volume E = volume K) :
    Model.coupling K E ((volume K)⁻¹ • (volume.restrict K).prod (volume.restrict E)) := by
  let μ := volume.restrict K
  let ν := volume.restrict E
  have hμ : μ univ = volume K := restrict_apply_univ K
  have hν : ν univ = volume K := (restrict_apply_univ E).trans hm
  have hfin : volume K < ∞ := hk.measure_lt_top
  have : IsFiniteMeasure μ := ⟨hμ.trans_lt hfin⟩
  have : IsFiniteMeasure ν := ⟨hν.trans_lt hfin⟩
  change Model.coupling K E ((volume K)⁻¹ • μ.prod ν)
  refine ⟨⟨?_⟩, ?_, ?_⟩
  · rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr (ENNReal.inv_ne_top.mpr hp))
      (measure_lt_top _ _)
  · rw [Measure.map_smul _ measurable_fst.aemeasurable, Measure.map_fst_prod, hν,
      smul_smul, ENNReal.inv_mul_cancel hp hfin.ne, one_smul]
  · rw [Measure.map_smul _ measurable_snd.aemeasurable, Measure.map_snd_prod, hμ,
      smul_smul, ENNReal.inv_mul_cancel hp hfin.ne, one_smul]

/-- Applies to every balanced convex potential. A finite first moment on
the target suffices even when its potential energy is infinite. -/
theorem correlation_nonneg_of_balance (hg : ConvexOn ℝ univ g)
    (hk : IsCompact K) (hp : volume K ≠ 0)
    (hbal : ∀ u, (∫ x in K, inner ℝ (gradient g x) u) = 0)
    (he : MeasurableSet E) (hm : volume E = volume K) (hi : IntegrableOn id E) :
    0 ≤ Model.correlation g K E := by
  let μ := volume.restrict K
  let ν := volume.restrict E
  let π := (volume K)⁻¹ • μ.prod ν
  let F := fun z : Model.X n × Model.X n => inner ℝ (gradient g z.1) z.2
  have : IsFiniteMeasure μ := ⟨(restrict_apply_univ K).trans_lt hk.measure_lt_top⟩
  have : IsFiniteMeasure ν := ⟨((restrict_apply_univ E).trans hm).trans_lt hk.measure_lt_top⟩
  have hπ : Model.coupling K E π := normalized_product_coupling hk hp hm
  obtain ⟨B,hB⟩ := coupling_correlation_bound hg hk he hi
  have hint : Integrable F (μ.prod ν) :=
    (integrable_smul_measure (ENNReal.inv_ne_zero.mpr hk.measure_lt_top.ne)
      (ENNReal.inv_ne_top.mpr hp)).mp (hB π hπ).1
  have hzero : (∫ z, F z ∂π) = 0 := by
    unfold π
    rw [integral_smul_measure,integral_prod_symm F hint]
    have hb (y) : (∫ x, F (x,y) ∂μ) = 0 := hbal y
    simp only [hb,integral_zero,smul_zero]
  unfold Model.correlation
  refine le_csSup ⟨B,?_⟩ ⟨π,hπ,hzero.symm⟩
  rintro _ ⟨σ,hσ,rfl⟩
  exact (le_abs_self _).trans (hB σ hσ).2

/-- For a fixed minimizing body the right-hand side depends on the
competitor only through an upper bound for Γ. -/
theorem perimeter_le_of_gap_le (hn : 1 ≤ n) (hv : 0 < v) (hg : Model.potential g)
    (hm : Model.convexMin g v K) (he : Model.adm v E) (hi : IntegrableOn id E)
    (hgap : Model.gap g K E ≤ A) :
    (Model.perimeter E).toReal ≤ (Model.perimeter K).toReal + Model.correlation g K K + A := by
  have hb (u : Model.X n) := (translate_balance_of_bounded_comparison hg.1 hm.1 u
    (fun _ => convex_min_bounded_comparison hn hv hg hm)).1
  have hp : volume K ≠ 0 := by rw [hm.2.1]; exact (ENNReal.ofReal_pos.mpr hv).ne'
  have hc := correlation_nonneg_of_balance hg.1 hm.1.1 hp hb he.2.1.1
    (he.2.2.trans hm.2.1.symm) hi
  unfold Model.gap at hgap
  linarith only [hc,hgap]

end Crossing.Contact
end
