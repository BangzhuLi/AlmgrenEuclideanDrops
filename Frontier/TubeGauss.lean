module

public import Frontier.TubeWeights

@[expose] public section

/-! Compact bases can be tested directly, without assuming a null boundary
in the tangent plane. We first replace the divergence almost everywhere. -/
open Set Filter MeasureTheory Metric LiMath.Analysis
open scoped Topology ContDiff NNReal ENNReal
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K : Set (Model.X n)} {p q u x y : Model.X n} {r t a b : ℝ}

variable {σ : Measure (Model.X n)} {N : Model.X n → Model.X n}

theorem tube_gauss_step (hg : GaussLaw K N volume σ)
    (hu : ‖u‖ = 1) (p : Model.X n) (hab : a < b)
    (C : Set (tangentSpace u)) (j : ℕ) :
    let w := fun x => tubeWeight C j (chartCoordinate hu (x-p))
    let s := fun x => inner ℝ u (x-p)
    let f := fun x => if s x ∈ Ioo a b then w x else 0
    let g := fun y => w y * slabHeight a b (s y) * inner ℝ (N y) u
    IntegrableOn f K volume ∧ IntegrableOn g (skin K) σ ∧
    (∫ x in K, f x) = ∫ y in skin K, g y ∂σ := by
  intro w s f g
  obtain ⟨L,hl⟩ := tube_lipschitz hu p hab C j
  let V := fun y => (w y * slabHeight a b (s y)) • u
  have hV : LipschitzWith L V := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have h := hl.dist_le_mul x y
    rw [dist_eq_norm] at h
    unfold V
    rw [dist_eq_norm,← sub_smul,norm_smul,hu,mul_one]
    exact h
  obtain ⟨hi,hj,he⟩ := hg V ⟨L,hV.lipschitzOnWith⟩
  have h1 : traceDiv V =ᵐ[volume.restrict K] f :=
    ae_restrict_of_ae (slab_trace_ae hu p hab
      (χ := tubeWeight C j) (fun z => (tubeWeight_bounds _ _ z).1) hl)
  have h2 : (fun y => inner ℝ (N y) (V y)) = g := by
    funext y
    exact real_inner_smul_right _ _ _
  rw [h2] at hj he
  exact ⟨hi.congr h1,hj,(integral_congr_ae h1).symm.trans he⟩

/-- The base is compact and nonempty. The two support hypotheses state
that the open prism lies in K and the saturated profile selects A. -/
theorem tube_gauss_limit [IsFiniteMeasure σ] (hk : Model.body K)
    (hg : GaussLaw K N volume σ) (hn : ∀ y ∈ skin K, ‖N y‖ = 1)
    (hu : ‖u‖ = 1) (p : Model.X n) (hab : a < b)
    {C : Set (tangentSpace u)} (hc : IsCompact C) (hne : C.Nonempty)
    {A : Set (Model.X n)} (ha : IsCompact A) (hsub : A ⊆ skin K)
    (hinside : {x : Model.X n | chartCoordinate hu (x-p) ∈ C ∧
      inner ℝ u (x-p) ∈ Ioo a b} ⊆ K)
    (hselect : ∀ y ∈ skin K,
      C.indicator (fun _ => (1:ℝ)) (chartCoordinate hu (y-p)) *
        slabHeight a b (inner ℝ u (y-p)) = A.indicator (fun _ => b-a) y) :
    volume.real {x : Model.X n | chartCoordinate hu (x-p) ∈ C ∧ inner ℝ u (x-p) ∈ Ioo a b} =
      (b-a) * ∫ y in A, inner ℝ (N y) u ∂σ := by
  let w := fun (j : ℕ) (x : Model.X n) => tubeWeight C j (chartCoordinate hu (x-p))
  let s := fun x : Model.X n => inner ℝ u (x-p)
  let D := {x : Model.X n | chartCoordinate hu (x-p) ∈ C ∧ s x ∈ Ioo a b}
  let f := fun j x => if s x ∈ Ioo a b then w j x else 0
  let g := fun j y => w j y * slabHeight a b (s y) * inner ℝ (N y) u
  have hm : MeasurableSet D :=
    (hc.measurableSet.preimage (show Continuous (fun x => chartCoordinate hu (x-p))
      by fun_prop).measurable).inter (measurableSet_Ioo.preimage
        (show Continuous s by unfold s; fun_prop).measurable)
  have hs : MeasurableSet (skin K) := by
    rw [skin_eq_frontier hk.1.isClosed hk.2.1 hk.2.2]
    exact isClosed_frontier.measurableSet
  have step := tube_gauss_step hg hu p hab C
  have : IsFiniteMeasure (volume.restrict K) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact hk.1.measure_lt_top⟩
  have hf : Tendsto (fun j => ∫ x in K, f j x) atTop (𝓝 (volume.real D)) := by
    have hl : Tendsto (fun j => ∫ x in K, f j x) atTop
        (𝓝 (∫ x in K, D.indicator (fun _ => (1 : ℝ)) x)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ))
        (fun j => (step j).1.aestronglyMeasurable) (integrable_const _) ?_ ?_
      · intro j
        filter_upwards with x
        unfold f
        split_ifs
        · have hb := tubeWeight_bounds C j (chartCoordinate hu (x-p))
          rw [Real.norm_eq_abs,abs_of_nonneg hb.1]
          exact hb.2
        · simp
      · filter_upwards with x
        apply tendsto_const_nhds.congr'
        filter_upwards [tubeWeight_eventually hc.isClosed hne (chartCoordinate hu (x-p))]
          with j hj
        change D.indicator (fun _ => (1:ℝ)) x = if s x ∈ Ioo a b then tubeWeight C j _ else 0
        rw [hj]
        by_cases hp : chartCoordinate hu (x-p) ∈ C <;> by_cases ht : s x ∈ Ioo a b <;>
          simp only [D,Set.indicator,Set.mem_ofPred,hp,ht,true_and,false_and,ite_true,ite_false]
    rw [setIntegral_indicator hm,inter_eq_right.mpr hinside,setIntegral_one_eq_measureReal] at hl
    exact hl
  have hb : Tendsto (fun j => ∫ y in skin K, g j y ∂σ) atTop
      (𝓝 (∫ y in skin K, A.indicator (fun z => (b-a)*inner ℝ (N z) u) y ∂σ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => b-a)
      (fun j => (step j).2.1.aestronglyMeasurable) (integrable_const _) ?_ ?_
    · intro j
      filter_upwards [ae_restrict_mem hs] with y hy
      have hw := tubeWeight_bounds C j (chartCoordinate hu (y-p))
      have ht := slabHeight_bounds hab (s y)
      have hi := abs_real_inner_le_norm (N y) u
      rw [hn y hy,hu,one_mul] at hi
      have hw' : 0 ≤ w j y := hw.1
      unfold g
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (mul_nonneg hw' ht.1)]
      exact (mul_le_of_le_one_right (mul_nonneg hw' ht.1) hi).trans
        ((mul_le_of_le_one_left ht.1 hw.2).trans ht.2)
    · filter_upwards [ae_restrict_mem hs] with y hy
      apply tendsto_const_nhds.congr'
      filter_upwards [tubeWeight_eventually hc.isClosed hne (chartCoordinate hu (y-p))]
        with j hj
      unfold g w s
      rw [hj,hselect y hy]
      by_cases h : y ∈ A <;> simp [h]
  rw [setIntegral_indicator ha.measurableSet,inter_eq_right.mpr hsub,
    integral_const_mul] at hb
  exact tendsto_nhds_unique hf (hb.congr' (Eventually.of_forall
    (fun j => (step j).2.2.symm)))

end Crossing.Contact
end
