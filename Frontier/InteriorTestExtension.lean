module

public import Frontier.Model
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

open Set Filter MeasureTheory MeasureTheory.Measure Metric
open scoped Topology ENNReal ContDiff Manifold
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K : Set (Model.X n)} {μ : Measure (Model.X n × Model.X n)}
  {a f : Model.X n → ℝ} {c : ℝ}

/-! Interior tests for a weighted first marginal on a convex body.
Smooth bounded approximations are cut off before the boundary. Both
volume and the joint law ignore that boundary by marginal domination. -/

private theorem uniform_c1_scalar_approx (hf : Continuous f) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : Model.X n → ℝ, ContDiff ℝ 1 g ∧ ∀ x, dist (g x) (f x) < ε := by
  obtain ⟨g,hg⟩ := exists_contMDiffMap_forall_mem_convex_of_local_const
    𝓘(ℝ, Model.X n) (n := 1) (t := fun x => ball (f x) ε)
    (fun x => convex_ball _ _) (by
      intro x
      refine ⟨f x,?_⟩
      filter_upwards [hf.continuousAt (ball_mem_nhds (f x) hε)] with y hy
      rw [mem_ball,dist_comm]
      exact hy)
  exact ⟨g,contMDiff_iff_contDiff.mp g.contMDiff,hg⟩

/-- Continuous compact tests have uniformly bounded C¹ approximants
supported strictly in the interior, converging there pointwise. -/
theorem exists_interior_c1_test_sequence (hk : IsCompact K)
    (hf : Continuous f) (hs : HasCompactSupport f) :
    ∃ (g : ℕ → Model.X n → ℝ) (B : ℝ), (∀ j, ContDiff ℝ 1 (g j)) ∧
      (∀ j, HasCompactSupport (g j)) ∧ (∀ j, tsupport (g j) ⊆ interior K) ∧
      (∀ j x, ‖g j x‖ ≤ B) ∧ ∀ x ∈ interior K, Tendsto (fun j => g j x) atTop (𝓝 (f x)) := by
  obtain ⟨b,hb,hb01,hbS,_⟩ := exists_contDiff_support_eq_eq_one_iff (n := 1)
    (isOpen_interior (s := K)) isClosed_empty (empty_subset _)
  obtain ⟨ε,hanti,hε,hlim⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  have ha (j) : ∃ a : Model.X n → ℝ, ContDiff ℝ 1 a ∧ range a ⊆ Icc 0 1 ∧
      Function.support a = {x | ε j < b x} ∧ (∀ x, 2 * ε j ≤ b x ↔ a x = 1) := by
    exact exists_contDiff_support_eq_eq_one_iff (n := 1)
      (isOpen_lt continuous_const hb.continuous)
      (isClosed_le continuous_const hb.continuous)
      (fun x hx => (show ε j < 2 * ε j by linarith [hε j]).trans_le hx)
  choose a hac hab has hao using ha
  choose u hus hud using fun j => uniform_c1_scalar_approx hf (hε j)
  let g := fun j x => a j x * u j x
  have hS (j) : tsupport (g j) ⊆ interior K := by
    refine (tsupport_mul_subset_left (f := a j) (g := u j)).trans ?_
    unfold tsupport
    rw [has j]
    have hsub : closure {x | ε j < b x} ⊆ {x | ε j ≤ b x} :=
      closure_minimal (fun x h => (show ε j < b x from h).le) (isClosed_le continuous_const hb.continuous)
    rw [← hbS]
    exact hsub.trans fun _ hx => (lt_of_lt_of_le (hε j) hx).ne'
  obtain ⟨C,hC⟩ := hs.exists_bound_of_continuous hf
  refine ⟨g,ε 0+C,fun j => (hac j).mul (hus j),?_,hS,?_,?_⟩
  · intro j
    exact hk.of_isClosed_subset (isClosed_tsupport _) ((hS j).trans interior_subset)
  · intro j x
    have ha' := hab j (mem_range_self x)
    have hdist : ‖u j x - f x‖ ≤ ε 0 := by
      rw [← dist_eq_norm]
      exact (hud j x).le.trans (hanti.antitone (Nat.zero_le j))
    have hle := (norm_le_norm_sub_add (u j x) (f x)).trans (add_le_add hdist (hC x))
    unfold g
    rw [norm_mul,Real.norm_of_nonneg ha'.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ha'.2).trans hle
  · intro x hx
    have hp : 0 < b x := lt_of_le_of_ne (hb01 (mem_range_self x)).1 (by
      rw [← hbS] at hx
      exact (Function.mem_support.mp hx).symm)
    have hu : Tendsto (fun j => u j x) atTop (𝓝 (f x)) :=
      tendsto_iff_dist_tendsto_zero.mpr
        (squeeze_zero (fun _ => dist_nonneg) (fun j => (hud j x).le) hlim)
    apply hu.congr'
    filter_upwards [hlim.eventually (gt_mem_nhds (half_pos hp))] with j hj
    have ha' := (hao j x).mp (by linarith)
    simp [g,ha']

/-- Weighted product-test identities on interior C¹ tests extend to
arbitrary continuous compact tests on the full source. The displacement
weight need not be nonnegative. -/
theorem weighted_marginal_test_extension [IsFiniteMeasure μ]
    (hk : Model.body K) (hm : μ.map Prod.fst ≤ volume.restrict K)
    (ha : Continuous a) (has : HasCompactSupport a)
    (h : ∀ g : Model.X n → ℝ, ContDiff ℝ 1 g → HasCompactSupport g →
      tsupport g ⊆ interior K →
      (∫ p, a p.2 * g p.1 ∂μ) = (∫ x, g x) * c)
    (f : Model.X n → ℝ) (hf : Continuous f) (hs : HasCompactSupport f) :
    (∫ p, a p.2 * f p.1 ∂μ) = (∫ x in K, f x) * c := by
  have : IsFiniteMeasure (volume.restrict K) :=
    ⟨by rw [restrict_apply_univ]; exact hk.1.measure_lt_top⟩
  have hvol : ∀ᵐ x ∂volume.restrict K, x ∈ interior K := by
    have hfr : ∀ᵐ x ∂(volume : Measure (Model.X n)), x ∉ frontier K := by
      apply ae_iff.mpr
      simpa using hk.2.1.addHaar_frontier volume
    filter_upwards [ae_restrict_mem hk.1.measurableSet,ae_restrict_of_ae hfr] with x hx hxf
    exact Classical.byContradiction fun hxi => hxf ⟨subset_closure hx,hxi⟩
  have hμ : ∀ᵐ p ∂μ, p.1 ∈ interior K :=
    ae_of_ae_map measurable_fst.aemeasurable (ae_mono hm hvol)
  obtain ⟨g,B,hgc,hgs,hgt,hgb,hgl⟩ := exists_interior_c1_test_sequence hk.1 hf hs
  obtain ⟨A,hA⟩ := has.exists_bound_of_continuous ha
  have lhs : Tendsto (fun j => ∫ p, a p.2 * g j p.1 ∂μ) atTop
      (𝓝 (∫ p, a p.2 * f p.1 ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => A * B)
      (fun j => ((ha.comp continuous_snd).mul
        ((hgc j).continuous.comp continuous_fst)).aestronglyMeasurable)
      (integrable_const _) ?_ ?_
    · intro j
      refine Eventually.of_forall fun p => ?_
      rw [norm_mul]
      exact mul_le_mul (hA _) (hgb j _) (norm_nonneg _) ((norm_nonneg _).trans (hA p.2))
    · filter_upwards [hμ] with p hp
      exact tendsto_const_nhds.mul (hgl p.1 hp)
  have rhs : Tendsto (fun j => ∫ x in K, g j x) atTop (𝓝 (∫ x in K, f x)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => B)
      (fun j => (hgc j).continuous.aestronglyMeasurable)
      (integrable_const _) (fun j => Eventually.of_forall (hgb j)) ?_
    exact hvol.mono (fun x hx => hgl x hx)
  have heq (j) : (∫ p, a p.2 * g j p.1 ∂μ) = (∫ x in K, g j x) * c := by
    rw [h _ (hgc j) (hgs j) (hgt j)]
    have hzero (x) (hx : x ∉ K) : g j x = 0 := by
      have ht : x ∉ tsupport (g j) := fun h' => hx (interior_subset (hgt j h'))
      exact (notMem_tsupport_iff_eventuallyEq.mp ht).eq_of_nhds
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
  simp_rw [heq] at lhs
  exact tendsto_nhds_unique lhs (rhs.mul_const c)


end Crossing.Contact
end
