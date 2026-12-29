module

public import Frontier.GapIdentity
public import Frontier.Splice
public import Frontier.TruncateFill

@[expose] public section

/-! Replacement measured against the first moment alone.
The nonnegative price L|y| - ∇g(x)·y lets us reuse the one-sided
nonnegative-cost splice without assuming any integrability of g on E. -/
open Set Filter MeasureTheory Metric
open scoped Topology ENNReal
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K E A C D : Set (Model.X n)} {g : Model.X n → ℝ}
    {ε L : ℝ} {π : Measure (Model.X n × Model.X n)}

theorem norm_potential (n : ℕ) : Model.potential (fun x : Model.X n => ‖x‖) :=
  ⟨convexOn_univ_norm, fun b => ⟨b,fun _ h => h⟩⟩

def correlationPrice (g : Model.X n → ℝ) (L : ℝ) (z : Model.X n × Model.X n) : ℝ≥0∞ :=
  ENNReal.ofReal (L * ‖z.2‖ - inner ℝ (gradient g z.1) z.2)

theorem correlationPrice_integral (hg : ConvexOn ℝ univ g) (hk : IsCompact K)
    (hl : ∀ x ∈ K, ‖gradient g x‖ ≤ L)
    (he : MeasurableSet E) (hi : IntegrableOn id E) (hπ : Model.coupling K E π) :
    0 ≤ L * (∫ y in E, ‖y‖) - ∫ z, inner ℝ (gradient g z.1) z.2 ∂π ∧
    (∫⁻ z, correlationPrice g L z ∂π) = ENNReal.ofReal
      (L * (∫ y in E, ‖y‖) - ∫ z, inner ℝ (gradient g z.1) z.2 ∂π) := by
  obtain ⟨_,hb⟩ := coupling_correlation_bound hg hk he hi
  obtain ⟨hj,hj'⟩ := lift_marginal_integral (g := fun y => L * ‖y‖)
    measurable_snd hπ.2.2 (hi.norm.const_mul L)
  have hz : ∀ᵐ z ∂π, 0 ≤ L * ‖z.2‖ - inner ℝ (gradient g z.1) z.2 := by
    filter_upwards [coupling_ae_product hk.measurableSet he hπ] with z h
    refine sub_nonneg.mpr ((le_abs_self _).trans ?_)
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (hl z.1 h.1) (norm_nonneg _))
  rw [← integral_const_mul,← hj',← integral_sub hj (hb π hπ).1]
  exact ⟨integral_nonneg_of_ae hz,(ofReal_integral_eq_lintegral_ofReal
    (hj.sub (hb π hπ).1) hz).symm⟩

theorem Replacement.linearCost_le (h : Replacement (fun x => ‖x‖) E A C D ε)
    (hg : ConvexOn ℝ univ g) (hk : IsCompact K) (hL : 0 ≤ L)
    (hl : ∀ x ∈ K, ‖gradient g x‖ ≤ L)
    (he : MeasurableSet E) (hv : volume E ≠ ⊤) (hi : IntegrableOn id E)
    (hπ : Model.coupling K (A ∪ D) π) :
    ∃ ν, Model.coupling K E ν ∧ (∫ z, Model.linearCost g z ∂π) ≤
      (∫ z, Model.linearCost g z ∂ν) + 2*L * ∫ y in C, ‖y‖ := by
  have ha : A ⊆ E := h.split ▸ (subset_union_left : A ⊆ A ∪ C)
  have hc : C ⊆ E := h.split ▸ (subset_union_right : C ⊆ A ∪ C)
  obtain ⟨ν,hν,hcost⟩ := splice_coupling hk.measurableSet h.keep h.tail h.sep
    (h.free.mono_left ha) h.mass hπ
  rw [h.split] at hν
  refine ⟨ν,hν,?_⟩
  have hj : IntegrableOn id (A ∪ D) :=
    (continuous_id.continuousOn.integrableOn_compact h.bound.isCompact_closure).mono_set
      subset_closure
  have hq := hcost (correlationPrice g L) (fun y => ENNReal.ofReal (2*L * ‖y‖))
    (continuous_const.mul continuous_norm).measurable.ennreal_ofReal (by
      intro x hx y _
      apply ENNReal.ofReal_le_ofReal
      have hb := (abs_real_inner_le_norm (gradient g x) y).trans
        (mul_le_mul_of_nonneg_right (hl x hx) (norm_nonneg _))
      dsimp only
      linarith only [neg_le_abs (inner ℝ (gradient g x) y),hb])
  obtain ⟨hn,hne⟩ := correlationPrice_integral hg hk hl he hi hν
  obtain ⟨hp,hpe⟩ := correlationPrice_integral hg hk hl h.finite.1 hj hπ
  have ht : 0 ≤ ∫ y in C, 2 * L * ‖y‖ :=
    integral_nonneg (fun _ => by positivity)
  have hci : IntegrableOn (fun y : Model.X n => 2*L * ‖y‖) C :=
    (hi.mono_set hc).norm.const_mul (2*L)
  rw [hne,hpe, ← ofReal_integral_eq_lintegral_ofReal hci
    (Eventually.of_forall fun _ => by positivity),
    ← ENNReal.ofReal_add hp ht, ENNReal.ofReal_le_ofReal_iff (add_nonneg hp ht),
    integral_const_mul] at hq
  rw [(coupling_linear_identity hg hk h.finite.1 hj hπ).2,
    (coupling_linear_identity hg hk he hi hν).2]
  have hmono := mul_le_mul_of_nonneg_left (h.potential_le (norm_potential n) hv hi.norm) hL
  linarith only [hq,hmono]

end Crossing.Contact
end
