module

public import Frontier.VariationScale
public import Frontier.BodyPerimeter

@[expose] public section

/-! The exact restoredVariation incurs a negligible energy change when
the actual raw volume has zero right derivative. No sign condition on
the mass defect or regularity of the new boundary is imposed. -/

open Set Filter Metric MeasureTheory MeasureTheory.Measure
open scoped Topology ENNReal Pointwise
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K E : Set (Model.X n)} {g ψ : Model.X n → ℝ} {s v w r R B : ℝ}

/-- Every raw hull at sufficiently small times belongs to the same
compact neighbourhood of the body. -/
theorem normalVariation_eventually_subset (hn : 1 ≤ n) (hk : Model.body K)
    (hr : 0 < r) (hs : InnerSpheres K r) (hψ : ContinuousOn ψ (frontier K)) :
    ∀ᶠ t in 𝓝 (0:ℝ), normalVariation K ψ t ⊆ K + closedBall 0 1 := by
  have hc := hk.1.of_isClosed_subset isClosed_frontier hk.1.isClosed.frontier_subset
  obtain ⟨M,hb⟩ := hc.exists_bound_of_continuousOn hψ
  have ht : ∀ᶠ t in 𝓝 (0:ℝ), |t-0| * M < 1 :=
    (show Continuous (fun t : ℝ => |t-0| * M) by fun_prop).continuousAt.eventually
      (gt_mem_nhds (by simp))
  filter_upwards [ht] with t h
  intro x hx
  obtain ⟨y,hy,hd⟩ := normalVariation_approximation hn hk hr hs hb t 0 x hx
  rw [normalVariation_zero hn hk] at hy
  refine mem_add.mpr ⟨y,hy,x-y,?_,by abel⟩
  rw [mem_closedBall,dist_zero_right,← dist_eq_norm]
  exact hd.trans h.le

private theorem repair_uniform_bound (hn : 1 ≤ n) (hk : Model.body K)
    (hr : 0 < r) (hs : InnerSpheres K r) (hψ : ContinuousOn ψ (frontier K))
    (hg : Model.potential g) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ x ∈ normalVariation K ψ t,
      |g 0| ≤ B ∧ |g x| ≤ B ∧ |g ((2 : ℝ) • x)| ≤ B := by
  have hc := hk.1.add (isCompact_closedBall (0 : Model.X n) 1)
  have hg' := continuousOn_univ.mp (hg.1.continuousOn isOpen_univ)
  obtain ⟨B,hB⟩ := (hc.union (hc.smul (2:ℝ))).exists_bound_of_continuousOn hg'.continuousOn
  refine ⟨max |g 0| B,(abs_nonneg _).trans (le_max_left _ _),?_⟩
  filter_upwards [(normalVariation_eventually_subset hn hk hr hs hψ).filter_mono
    nhdsWithin_le_nhds] with t ht
  intro x hx
  refine ⟨le_max_left _ _,?_,?_⟩
  · rw [← Real.norm_eq_abs]
    exact (hB x (Or.inl (ht hx))).trans (le_max_right _ _)
  · rw [← Real.norm_eq_abs]
    exact (hB _ (Or.inr (smul_mem_smul_set (ht hx)))).trans (le_max_right _ _)

/-- A finite limit for the right difference quotient gives the desired
limit even if the value at zero itself is unspecified. -/
theorem limit_of_right_quotient {f : ℝ → ℝ} {a b : ℝ}
    (h : Tendsto (fun t => (f t - a) / t) (𝓝[>] (0:ℝ)) (𝓝 b)) :
    Tendsto f (𝓝[>] (0:ℝ)) (𝓝 a) := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] (0:ℝ)) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have he := (h.mul ht).add_const a
  rw [mul_zero,zero_add] at he
  refine he.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht'
  rw [div_mul_cancel₀ _ (show 0 < t from ht').ne',sub_add_cancel]

/-- Quantitative cost for a candidate before and after replacing its
mass by v. The right hand side vanishes at exact equality. -/
theorem repair_difference_quotient (hn : 1 ≤ n) (hv : 0 < v)
    (he : Model.body E) (hg : Model.potential g)
    (hw : v / 2 ≤ volume.real E) (hB : 0 ≤ B)
    (hb : ∀ x ∈ E, |g 0| ≤ B ∧ |g x| ≤ B ∧ |g ((2 : ℝ) • x)| ≤ B)
    (t : ℝ) :
    let c := (v / volume.real E) ^ (n : ℝ)⁻¹
    |((Model.energy g (c • E)).toReal - (Model.energy g E).toReal) / t| ≤
      |(volume.real E - v) / t| / volume.real E *
      (|(Model.energy g E).toReal| + B*volume.real E + 2*B*v) := by
  intro c
  obtain ⟨hs,hs',heq,_,_⟩ := repair_scale_spec hn hv he hw
  have hw' := (half_pos hv).trans_le hw
  have h := repair_energy_control hn he.1 (body_perimeter_lt_top he) hg hB hb hs hs'
  rw [heq,div_mul_cancel₀ _ hw'.ne',div_sub_one hw'.ne',abs_div,
    abs_of_pos hw',abs_sub_comm v] at h
  rw [abs_div,abs_div]
  exact (div_le_div_of_nonneg_right h (abs_nonneg t)).trans_eq (by ring)

/-- For a single speed, only trace continuity, zero volume derivative
and a finite raw energy limit are needed for the restoration. -/
theorem variation_repair_of_energy_limit (hn : 1 ≤ n) (hv : 0 < v)
    (hg : Model.potential g) (hk : Model.body K) (hr : 0 < r) (hs : InnerSpheres K r)
    (hψ : ContinuousOn ψ (frontier K)) {b : ℝ}
    (hvol : Tendsto (fun t => (volume.real (normalVariation K ψ t) - v) / t)
      (𝓝[>] (0:ℝ)) (𝓝 0))
    (henergy : Tendsto (fun t => (Model.energy g (normalVariation K ψ t)).toReal)
      (𝓝[>] (0:ℝ)) (𝓝 b)) :
    let U := normalVariation K ψ
    let F := fun t => (Model.energy g (U t)).toReal
    let R := restoredVariation K v ψ
    (∀ᶠ t in 𝓝[>] (0:ℝ), Model.energy g (U t) = (F t : EReal) ∧
        Model.body (R t) ∧ volume (R t) = ENNReal.ofReal v ∧ Model.energy g (R t) < ⊤) ∧
    Tendsto (fun t => ((Model.energy g (R t)).toReal - F t) / t)
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
  intro U F R
  obtain ⟨B,hB,hb⟩ := repair_uniform_bound hn hk hr hs hψ hg
  have hE : ∀ᶠ t in 𝓝[>] (0:ℝ), Model.body (U t) :=
    (normalVariation_eventually_body hn hk hr hs hψ).filter_mono nhdsWithin_le_nhds
  have hw : Tendsto (fun t => volume.real (U t)) (𝓝[>] (0:ℝ)) (𝓝 v) :=
    limit_of_right_quotient hvol
  have hw' := hw.eventually_const_le (half_lt_self hv)
  constructor
  · filter_upwards [hE,hw'] with t ht ht'
    obtain ⟨_,_,_,hc,hvol'⟩ := repair_scale_spec hn hv ht ht'
    have he := energy_eq_real_bounded ⟨ht.1.measurableSet,body_perimeter_lt_top ht⟩
      ht.1.isBounded hg
    refine ⟨?_,hc,hvol',?_⟩
    · change Model.energy g (U t) = ((Model.energy g (U t)).toReal : EReal)
      rw [he,EReal.toReal_coe]
    · exact (energy_eq_real_bounded ⟨hc.1.measurableSet,body_perimeter_lt_top hc⟩
        hc.1.isBounded hg).trans_lt (EReal.coe_lt_top _)
  · have hh := (hvol.abs.div hw hv.ne').mul
      ((henergy.abs.add (hw.const_mul B)).add_const (2*B*v))
    rw [abs_zero,zero_div,zero_mul] at hh
    apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
    refine squeeze_zero' (Eventually.of_forall (fun _ => abs_nonneg _)) ?_ hh
    filter_upwards [hE,hw',hb] with t ht ht' hbt
    exact repair_difference_quotient hn hv ht hg ht' hB hbt t

/-- Original first variations suffice at a convex-class minimizer. -/
theorem variation_repair (hn : 1 ≤ n) (hv : 0 < v)
    (hg : Model.potential g) (hm : Model.convexMin g v K)
    (hψ : Continuous ψ) {d : ℝ}
    (hvol : Tendsto (fun t => (volume.real (normalVariation K ψ t) - v) / t)
      (𝓝[>] (0:ℝ)) (𝓝 0))
    (henergy : Tendsto (fun t => ((Model.energy g (normalVariation K ψ t)).toReal -
      (Model.energy g K).toReal) / t) (𝓝[>] (0:ℝ)) (𝓝 d)) :
    let U := normalVariation K ψ
    let F := fun t => (Model.energy g (U t)).toReal
    let R := restoredVariation K v ψ
    (∀ᶠ t in 𝓝[>] (0:ℝ), Model.energy g (U t) = (F t : EReal) ∧
        Model.body (R t) ∧ volume (R t) = ENNReal.ofReal v ∧ Model.energy g (R t) < ⊤) ∧
    Tendsto (fun t => ((Model.energy g (R t)).toReal - F t) / t)
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
  obtain ⟨r,hr,hs,_⟩ := convex_min_regular hn hv hg hm
  exact variation_repair_of_energy_limit hn hv hg hm.1 hr hs hψ.continuousOn hvol
    (limit_of_right_quotient henergy)

/-- The remaining inputs are the actual raw volume and energy first
variations for centered speeds. The finite energy and admissibility
statements do not occur in this predicate. -/
def RawMeanZeroFirstVariation (K : Set (Model.X n)) (g : Model.X n → ℝ) (v : ℝ) : Prop :=
  let μ := (hausdorffMeasure ((n-1 : ℕ) : ℝ)).restrict (frontier K)
  ∀ ψ : Model.X n → ℝ, Continuous ψ → ConcaveOn ℝ univ ψ → (∫ x, ψ x ∂μ) = 0 →
    let U := normalVariation K ψ
    ∃ a : ℝ, 0 < a ∧
      Tendsto (fun t => (volume.real (U t) - v) / t) (𝓝[>] (0:ℝ)) (𝓝 0) ∧
      Tendsto (fun t => ((Model.energy g (U t)).toReal - (Model.energy g K).toReal) / t)
        (𝓝[>] (0:ℝ)) (𝓝 (a * ∫ x, (signedMean K x + g x) * ψ x ∂μ))

theorem mean_zero_variation_of_raw (hn : 1 ≤ n) (hv : 0 < v)
    (hg : Model.potential g) (hm : Model.convexMin g v K)
    (h : RawMeanZeroFirstVariation K g v) : MeanZeroFirstVariation K g v := by
  intro ψ hψ hc hz
  obtain ⟨a,ha,hvol,henergy⟩ := h ψ hψ hc hz
  obtain ⟨he,hcost⟩ := variation_repair hn hv hg hm hψ hvol henergy
  exact ⟨a,fun t => (Model.energy g (normalVariation K ψ t)).toReal,ha,he,henergy,hcost⟩

/-- Conditional only on the two raw first variations. -/
theorem convex_min_prescribed_of_raw_variation (hn : 1 ≤ n) (hv : 0 < v)
    (hg : Model.potential g) (hm : Model.convexMin g v K)
    (h : RawMeanZeroFirstVariation K g v) :
    ∀ᵐ x ∂(hausdorffMeasure ((n-1 : ℕ) : ℝ)).restrict (frontier K),
      signedMean K x + g x = surfacePressure K g :=
  convex_min_prescribed_of_mean_zero_variation hn hv hg hm
    (mean_zero_variation_of_raw hn hv hg hm h)

end Crossing.Contact
end
