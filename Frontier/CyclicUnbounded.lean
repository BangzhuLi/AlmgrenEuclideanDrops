import Frontier.Existence
import Mathlib.MeasureTheory.Measure.Portmanteau

/-! Paper I §4. Cyclic plans for arbitrary finite marginals of equal positive
mass. Only the clipped scores are optimized. No correlation moment, density,
diameter, or preselected plan is required for either marginal. -/

open Set MeasureTheory Filter
open scoped NNReal ENNReal Topology
noncomputable section

namespace Crossing.Cycles

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- A finite cycle can be tested on moving relations using pointwise
approximants. The approximants need only be admissible eventually for each
point separately. No single index has to work for the entire relation. -/
theorem cyclic_of_eventually_approx {ι : Type*} {l : Filter ι} [l.NeBot]
    {Γ : Set (X × X)} {Δ : ι → Set (X × X)} (hΔ : ∀ i, Cyclic (Δ i))
    (hp : ∀ a : Γ, ∃ p : ι → X × X, Tendsto p l (𝓝 a.val) ∧ ∀ᶠ i in l, p i ∈ Δ i) :
    Cyclic Γ := by
  choose p ht hm using hp
  intro b path
  have step (a : Γ) (s : List Γ) :
      ∃ F : ι → ℝ, Tendsto F l (𝓝 (gain a s b.val.1)) ∧
        ∀ᶠ i in l, ∃ (z : Δ i) (q : List (Δ i)),
          z.val = p a i ∧ gain z q (p b i).1 = F i := by
    induction s generalizing a with
    | nil =>
      refine ⟨fun i => inner ℝ (p a i).2 ((p b i).1 - (p a i).1), ?_, ?_⟩
      · rw [gain]
        exact (ht a).snd_nhds.inner ((ht b).fst_nhds.sub (ht a).fst_nhds)
      · filter_upwards [hm a] with i hi
        exact ⟨⟨p a i, hi⟩, [], rfl, rfl⟩
    | cons c s ih =>
      obtain ⟨G, hG, hq⟩ := ih c
      refine ⟨fun i => inner ℝ (p a i).2 ((p c i).1 - (p a i).1) + G i, ?_, ?_⟩
      · rw [gain]
        exact ((ht a).snd_nhds.inner ((ht c).fst_nhds.sub (ht a).fst_nhds)).add hG
      · filter_upwards [hm a, hq] with i hi hs
        obtain ⟨z, q, hz, he⟩ := hs
        refine ⟨⟨p a i, hi⟩, z :: q, rfl, ?_⟩
        rw [gain, he, hz]
  obtain ⟨F, hF, hq⟩ := step b path
  apply le_of_tendsto hF
  filter_upwards [hq] with i hi
  obtain ⟨z, q, hz, he⟩ := hi
  rw [← he, ← hz]
  exact hΔ i z q

end Crossing.Cycles

namespace Crossing.OT
open LiMath.Measure.Plans

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    {ν σ : Measure X}

/-- A point of the limiting support admits approximants in every moving
support, converging along the given filter. -/
theorem tendsto_support_point {Z : Type*} [MetricSpace Z] [ProperSpace Z]
    [MeasurableSpace Z] [BorelSpace Z] {ι : Type*} {l : Filter ι}
    {π : ι → ProbabilityMeasure Z} {ρ : ProbabilityMeasure Z}
    (ht : Tendsto π l (𝓝 ρ)) {x : Z} (hx : x ∈ ρ.toMeasure.support) :
    ∃ p : ι → Z, Tendsto p l (𝓝 x) ∧ ∀ i, p i ∈ (π i).toMeasure.support := by
  have pick (i : ι) : ∃ y ∈ (π i).toMeasure.support,
      Metric.infDist x (π i).toMeasure.support = dist x y :=
    Measure.isClosed_support.exists_infDist_eq_dist (Measure.nonempty_support
      (MeasureTheory.IsProbabilityMeasure.ne_zero (π i).toMeasure)) x
  choose p hp he using pick
  refine ⟨p, Metric.tendsto_nhds.mpr ?_, hp⟩
  intro ε hε
  have hpos := (Measure.mem_support_iff_forall x).mp hx _ (Metric.ball_mem_nhds x hε)
  have h := hpos.trans_le
    (ProbabilityMeasure.le_liminf_measure_open_of_tendsto ht Metric.isOpen_ball)
  filter_upwards [eventually_lt_of_lt_liminf h] with i hi
  obtain ⟨y, hy, hy'⟩ := Measure.nonempty_inter_support_of_pos hi
  rw [dist_comm, ← he i]
  apply lt_of_le_of_lt (Metric.infDist_le_dist_of_mem hy')
  rw [dist_comm]
  exact Metric.mem_ball.mp hy

/-- On a prescribed bounded window, maximize a bounded score agreeing with
the pairing throughout the window, including all crossed pairs. -/
theorem exists_local_cyclic (ν σ : Measure X) [IsProbabilityMeasure ν]
    [IsProbabilityMeasure σ] (R : ℝ≥0) :
    ∃ π ∈ plans ν σ, Cycles.Cyclic
      (π.toMeasure.support ∩ ({x : X | ‖x‖ ≤ R} ×ˢ {y : X | ‖y‖ ≤ R})) := by
  obtain ⟨f, hf, hb, heq⟩ := exists_score (X := X) R R
  obtain ⟨π, hπ, h₁, h₂, hopt⟩ := exists_max_plan_bounded ν σ hf hb
  refine ⟨π.toProbabilityMeasure, mem_plans_iff.mpr ⟨h₁, h₂⟩, ?_⟩
  refine support_cyclic (π := π) hf hb ?_ inter_subset_left
    (fun a b => heq _ _ b.property.2.1 a.property.2.2)
  intro ρ hp hx hy
  exact hopt ρ hp (hx.trans h₁) (hy.trans h₂)

/-- On the compact set of plans, a cluster point of expanding-window
maximizers has cyclically monotone full support. -/
theorem probability_cyclic_unbounded (ν σ : Measure X) [IsProbabilityMeasure ν]
    [IsProbabilityMeasure σ] :
    ∃ π ∈ plans ν σ, Cycles.Cyclic π.toMeasure.support := by
  choose π hπ hcy using fun i : ℕ => exists_local_cyclic ν σ i
  obtain ⟨ρ, hρ, hc⟩ := (isCompact_plans ν σ).exists_mapClusterPt_of_frequently
    (l := atTop) (f := π) (Eventually.of_forall hπ).frequently
  let l := comap π (𝓝 ρ) ⊓ (atTop : Filter ℕ)
  have hl : l.NeBot := by
    simpa only [l, MapClusterPt, ClusterPt, ← Filter.push_pull', map_neBot_iff] using hc
  have ht : Tendsto π l (𝓝 ρ) := tendsto_comap.mono_left inf_le_left
  have hi : Tendsto (fun i : ℕ => (i : ℝ)) l atTop :=
    tendsto_natCast_atTop_atTop.mono_left inf_le_right
  refine ⟨ρ, hρ, Cycles.cyclic_of_eventually_approx (l := l) hcy ?_⟩
  intro a
  obtain ⟨p, hp, hm⟩ := tendsto_support_point ht a.property
  refine ⟨p, hp, ?_⟩
  have hx := hp.fst_nhds.norm.eventually (gt_mem_nhds (lt_add_one ‖a.val.1‖))
  have hy := hp.snd_nhds.norm.eventually (gt_mem_nhds (lt_add_one ‖a.val.2‖))
  filter_upwards [hx, hy, hi.eventually (eventually_ge_atTop (‖a.val.1‖ + 1)),
    hi.eventually (eventually_ge_atTop (‖a.val.2‖ + 1))] with i h₁ h₂ h₃ h₄
  simp only [NNReal.coe_natCast]
  exact ⟨hm i, le_trans (le_of_lt h₁) h₃, le_trans (le_of_lt h₂) h₄⟩

/-- No moment or support assumptions are required. In particular neither
marginal needs an integrable norm or a finite quadratic cost. -/
theorem finite_cyclic_unbounded [IsFiniteMeasure ν] [IsFiniteMeasure σ]
    (hm : ν univ = σ univ) (hn : ν univ ≠ 0) :
    ∃ (π : Measure (X × X)) (Γ : Set (X × X)),
      π.map Prod.fst = ν ∧ π.map Prod.snd = σ ∧ Cycles.Cyclic Γ ∧
      ∀ᵐ z ∂π, z ∈ Γ := by
  have hν : IsProbabilityMeasure ((ν univ)⁻¹ • ν) :=
    ⟨ENNReal.inv_mul_cancel hn (measure_ne_top _ _)⟩
  have hσ : IsProbabilityMeasure ((ν univ)⁻¹ • σ) := by
    rw [hm]
    exact ⟨ENNReal.inv_mul_cancel (fun h => hn (hm.trans h)) (measure_ne_top _ _)⟩
  obtain ⟨π, hπ, hcy⟩ := probability_cyclic_unbounded ((ν univ)⁻¹ • ν) ((ν univ)⁻¹ • σ)
  obtain ⟨h₁, h₂⟩ := mem_plans_iff.mp hπ
  refine ⟨ν univ • π.toMeasure, π.toMeasure.support, ?_, ?_, hcy,
    Measure.ae_smul_measure Measure.support_mem_ae _⟩
  · rw [Measure.map_smul _ measurable_fst.aemeasurable, h₁, smul_smul,
      ENNReal.mul_inv_cancel hn (measure_ne_top _ _), one_smul]
  · rw [Measure.map_smul _ measurable_snd.aemeasurable, h₂, smul_smul,
      ENNReal.mul_inv_cancel hn (measure_ne_top _ _), one_smul]

end Crossing.OT
