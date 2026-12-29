module

public import Frontier.MixedCenter

@[expose] public section

/-! A single translation from a smooth L² + L¹ approximation.
Only the derivative budget and the uniform range are required
before taking a subsequence of centers. -/
open Set Filter MeasureTheory MeasureTheory.Measure Metric
open scoped Topology ENNReal ContDiff Pointwise
noncomputable section
namespace Crossing.Contact

variable {n : ℕ} {V : Set (Model.X n)} {Z : Model.X n → Model.X n} {B R : ℝ}


variable {g h : Model.X n → ℝ}

/-- A derivative split into a square-integrable and an integrable
part controls the mixed cost, even if the split is only a.e. -/
theorem mixedSlope_budget (hb : Bornology.IsBounded V) (hZ : ContDiff ℝ 1 Z)
    (hg : IntegrableOn (fun x => g x ^ 2) V volume)
    (hh : IntegrableOn (fun x => |h x|) V volume)
    (hle : ∀ᵐ x ∂volume.restrict V, ‖fderiv ℝ Z x‖ ≤ g x + h x) :
    (∫ x in V, mixedSlope Z x) ≤ 4 * ((∫ x in V, g x^2) + ∫ x in V, |h x|) := by
  have hi : IntegrableOn (mixedSlope Z) V volume :=
    ((mixedSlope_continuous hZ).continuousOn.integrableOn_compact
      hb.isCompact_closure).mono_set subset_closure
  rw [← integral_add hg hh,← integral_const_mul]
  refine integral_mono_ae hi ((hg.add hh).const_mul 4) ?_
  filter_upwards [hle] with x hx
  let s := ‖fderiv ℝ Z x‖
  change min (s^2) s ≤ 4 * (g x^2 + |h x|)
  by_cases hsg : s ≤ 2*g x
  · refine (min_le_left _ _).trans ?_
    have hl := pow_le_pow_left₀ (show 0 ≤ s from norm_nonneg _) hsg 2
    linarith only [hl,abs_nonneg (h x)]
  · refine (min_le_right _ _).trans ?_
    change s ≤ g x + h x at hx
    linarith only [hx,hsg,le_abs_self (h x),abs_nonneg (h x),sq_nonneg (g x)]

variable {W : ℕ → Model.X n → Model.X n} {G H : ℕ → Model.X n → ℝ}
  {ε : ℕ → ℝ} {C δ : ℝ}

/-- Uniformly bounded C¹ approximants with an L² + L¹ derivative
budget give one center for the limit. We also prove integrability to
avoid using a zero value assigned to an undefined integral. -/
theorem exists_center_of_mixed_approx
    (hm : MeasurableSet V) (hb : Bornology.IsBounded V) (hv : Convex ℝ V)
    (hpos : volume V ≠ 0)
    (hR : 0 ≤ R) (hB : 0 ≤ B) (hr : ∀ x ∈ V, ‖x‖ ≤ R)
    (hw : ∀ j, ContDiff ℝ 1 (W j))
    (hwB : ∀ j x, x ∈ V → ‖W j x‖ ≤ B)
    (hg : ∀ j, IntegrableOn (fun x => G j x ^ 2) V volume)
    (hh : ∀ j, IntegrableOn (fun x => |H j x|) V volume)
    (hle : ∀ j, ∀ᵐ x ∂volume.restrict V, ‖fderiv ℝ (W j) x‖ ≤ G j x + H j x)
    (hbudget : ∀ j, (∫ x in V, G j x ^ 2) + (∫ x in V, |H j x|) ≤ C*δ + ε j)
    (he : Tendsto ε atTop (𝓝 0))
    (hlim : ∀ᵐ x ∂volume.restrict V, Tendsto (fun j => W j x) atTop (𝓝 (Z x))) :
    ∃ u : Model.X n, ‖u‖ ≤ B ∧ IntegrableOn (fun x => ‖Z x-u‖^2) V volume ∧
      (∫ x in V, ‖Z x-u‖^2) ≤ (4 * mixedPoincareConstant n R B * C) * δ := by
  choose u hu hu' using fun j =>
    exists_mixed_smooth_center hm hb hv hpos (hw j) hR hB hr (hwB j)
  obtain ⟨a,ha,φ,hφ,hua⟩ := (isCompact_closedBall (0 : Model.X n) B).tendsto_subseq
    (x := u) (fun j => mem_closedBall_zero_iff.mpr (hu j))
  let F := fun j x => ‖W (φ j) x-u (φ j)‖^2
  let f := fun x => ‖Z x-a‖^2
  have hfin : volume V ≠ ⊤ :=
    ((measure_mono subset_closure).trans_lt hb.isCompact_closure.measure_lt_top).ne
  have hconst : IntegrableOn (fun _ => (2*B)^2) V volume := integrableOn_const hfin
  have hmeas (j) : AEStronglyMeasurable (F j) (volume.restrict V) :=
    ((((hw (φ j)).continuous.sub continuous_const).norm).pow 2).aestronglyMeasurable
  have hdom (j) : ∀ᵐ x ∂volume.restrict V, ‖F j x‖ ≤ (2*B)^2 := by
    filter_upwards [ae_restrict_mem hm] with x hx
    unfold F
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans ?_) 2
    linarith only [hwB (φ j) x hx,hu (φ j)]
  have hf : ∀ᵐ x ∂volume.restrict V, Tendsto (fun j => F j x) atTop (𝓝 (f x)) := by
    filter_upwards [hlim] with x hx
    exact (((hx.comp hφ.tendsto_atTop).sub hua).norm).pow 2
  have hi : IntegrableOn f V volume := by
    refine hconst.mono' (aestronglyMeasurable_of_tendsto_ae _ hmeas hf) ?_
    filter_upwards [hf,ae_all_iff.mpr hdom] with x hx hxb
    exact le_of_tendsto hx.norm (Eventually.of_forall hxb)
  refine ⟨a,mem_closedBall_zero_iff.mp ha,hi,?_⟩
  have hcost := tendsto_integral_of_dominated_convergence _ hmeas hconst hdom hf
  let P := mixedPoincareConstant n R B
  have hp : 0 ≤ P := by unfold P mixedPoincareConstant; positivity
  have bound (j) : (∫ x in V, F j x) ≤ P * (4 * (C*δ + ε (φ j))) :=
    (hu' (φ j)).trans (mul_le_mul_of_nonneg_left
      ((mixedSlope_budget hb (hw _) (hg _) (hh _) (hle _)).trans
        (mul_le_mul_of_nonneg_left (hbudget _) (by norm_num))) hp)
  have hε := (((he.comp hφ.tendsto_atTop).const_add (C*δ)).const_mul 4).const_mul P
  rw [add_zero] at hε
  refine (le_of_tendsto_of_tendsto hcost hε (Eventually.of_forall bound)).trans_eq ?_
  unfold P
  ring


end Crossing.Contact
end
