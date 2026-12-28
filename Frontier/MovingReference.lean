import Frontier.AlignmentFamily

/-! Moving convex sources and shifts in Paper I cor:limitlayer. -/
open Set Filter MeasureTheory Metric
open scoped Topology ENNReal
noncomputable section
namespace Crossing.Contact.Alignment
variable {n : ℕ} {K E A B : Set (Model.X n)}
  {S : ℕ → Set (Model.X n)} {u : Model.X n} {t : ℕ → Model.X n}

theorem moving_source_symmDiff (hk : Model.body K) (hs : ∀ j, Model.body (S j))
    (hhaus : Tendsto (fun j => hausdorffDist (S j) K) atTop (𝓝 0))
    (ht : Tendsto t atTop (𝓝 u)) :
    Tendsto (fun j => volume.real (symmDiff (shift (S j) (t j)) (shift K u)))
      atTop (𝓝 0) := by
  obtain ⟨p,hp⟩ := hk.2.2
  obtain ⟨r,hr,hb⟩ := nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp hp)
  have hS := symmDiff_of_hausdorff hk.1 (hk.2.2.mono interior_subset) hk.2.1
    (fun j => (hs j).1) (fun j => (hs j).2.2.mono interior_subset) (fun j => (hs j).2.1) hhaus
  have hS' : Tendsto (fun j => volume.real (symmDiff (S j) K)) atTop (𝓝 0) := by
    simpa only [Measure.real,Function.comp_def,ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hS
  have hg : Tendsto (fun j => gap u (t j)) atTop (𝓝 0) := by
    have ht' := (tendsto_const_nhds (x := u)).sub ht
    simpa only [gap,sub_self,norm_zero,min_eq_right zero_le_one]
      using (tendsto_const_nhds (x := (1:ℝ))).min ht'.norm
  have hlim := hS'.add (hg.const_mul (factor n (volume.real K) r))
  rw [mul_zero,zero_add] at hlim
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun j => ?_) hlim
  have hf := (shift_volume (hs j).1.measurableSet (t j)).trans_ne (hs j).1.measure_ne_top
  have hg' := (shift_volume hk.1.measurableSet (t j)).trans_ne hk.1.measure_ne_top
  refine (measureReal_symmDiff_le (shift K u) hf hg').trans
    (add_le_add ?_ (reference_mass hk hr hb u (t j)))
  have he : symmDiff (shift (S j) (t j)) (shift K (t j)) =
      shift (symmDiff (S j) K) (t j) := by
    ext x
    simp only [shift,mem_symmDiff,mem_preimage]
  rw [he,Measure.real,shift_volume ((hs j).1.measurableSet.symmDiff hk.1.measurableSet)]
  exact le_rfl

theorem mass_tendsto (hk : Model.body K) (hs : ∀ j, Model.body (S j))
    (hhaus : Tendsto (fun j => hausdorffDist (S j) K) atTop (𝓝 0))
    (hef : volume E ≠ ⊤) (ht : Tendsto t atTop (𝓝 u)) :
    Tendsto (fun j => mass (S j) E (t j)) atTop (𝓝 (mass K E u)) := by
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _)
    (fun j => ?_) (moving_source_symmDiff hk hs hhaus ht))
  have hf := (shift_volume (hs j).1.measurableSet (t j)).trans_ne (hs j).1.measure_ne_top
  have hg := (shift_volume hk.1.measurableSet u).trans_ne hk.1.measure_ne_top
  have h₁ := measureReal_symmDiff_le (shift K u) hef hf
  have h₂ := measureReal_symmDiff_le (shift (S j) (t j)) hef hg
  rw [symmDiff_comm (shift K u)] at h₂
  rw [Real.norm_eq_abs,abs_le]
  unfold mass
  constructor <;> linarith only [h₁,h₂]

private theorem moving_domain_finite (he : volume E ≠ ⊤) (ha : volume A ≠ ⊤) :
    volume (symmDiff E A) ≠ ⊤ :=
  ne_top_of_le_ne_top (measure_union_lt_top he.lt_top ha.lt_top).ne
    (measure_mono symmDiff_subset_union)

/-- No continuity of the test weight or boundary regularity of the
fixed measurable target is required. -/
theorem varying_source_integral_abs_le (he : MeasurableSet E) (hef : volume E ≠ ⊤)
    (ha : MeasurableSet A) (haf : volume A ≠ ⊤) (hb : MeasurableSet B) (hbf : volume B ≠ ⊤)
    {f : Model.X n → ℝ} (hf : Measurable f) (h₀ : ∀ x, 0 ≤ f x) (h₁ : ∀ x, f x ≤ 1) :
    |(∫ x in symmDiff E A, f x) - ∫ x in symmDiff E B, f x| ≤
      volume.real (symmDiff A B) := by
  let D := symmDiff E A
  let F := symmDiff E B
  let U := symmDiff A B
  have hD : MeasurableSet D := he.symmDiff ha
  have hF : MeasurableSet F := he.symmDiff hb
  have hU : MeasurableSet U := ha.symmDiff hb
  have hi (S) (hs : MeasurableSet S) (ht : volume S ≠ ⊤) :
      Integrable (S.indicator f) volume := by
    apply (integrable_indicator_iff hs).mpr
    refine (integrableOn_const (C := (1:ℝ)) ht).mono' hf.aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (h₀ x)]
    exact h₁ x
  have iD := hi _ hD (moving_domain_finite hef haf)
  have iF := hi _ hF (moving_domain_finite hef hbf)
  have iU : Integrable (U.indicator (fun _ => (1:ℝ))) volume :=
    (integrable_indicator_iff hU).mpr (integrableOn_const (moving_domain_finite haf hbf))
  rw [← integral_indicator hD,← integral_indicator hF,← integral_sub iD iF,← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  have h : (∫ x, U.indicator (fun _ => (1:ℝ)) x) = volume.real U := by
    rw [integral_indicator hU,setIntegral_one_eq_measureReal]
  change _ ≤ volume.real U
  rw [← h]
  apply integral_mono (iD.sub iF).norm iU
  intro x
  change ‖D.indicator f x - F.indicator f x‖ ≤ U.indicator (fun _ => (1:ℝ)) x
  by_cases hE : x ∈ E <;> by_cases hA : x ∈ A <;> by_cases hB : x ∈ B <;>
    simp [D,F,U,Set.mem_symmDiff,hE,hA,hB,Real.norm_of_nonneg (h₀ x),h₁ x]

theorem layer_tendsto_of_weight (hn : 1 ≤ n) (hk : Model.body K)
    (hs : ∀ j, Model.body (S j))
    (hhaus : Tendsto (fun j => hausdorffDist (S j) K) atTop (𝓝 0))
    (he : MeasurableSet E) (hef : volume E ≠ ⊤) (ht : Tendsto t atTop (𝓝 u))
    (hw : ∀ y, Tendsto (fun j => weight (S j) (t j) y) atTop (𝓝 (weight K u y))) :
    Tendsto (fun j => layer (S j) E (t j)) atTop (𝓝 (layer K E u)) := by
  let D := symmDiff E (shift K u)
  have hf := (shift_volume hk.1.measurableSet u).trans_ne hk.1.measure_ne_top
  have hd : volume D ≠ ⊤ := moving_domain_finite hef hf
  have hG : Tendsto (fun j => ∫ y in D, weight (S j) (t j) y) atTop (𝓝 (layer K E u)) := by
    unfold layer
    refine tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ))
      (fun j => (weight_continuous hn (hs j) _).aestronglyMeasurable) (integrableOn_const hd)
      (fun j => Eventually.of_forall fun y => ?_) (Eventually.of_forall hw)
    rw [Real.norm_of_nonneg (weight_nonneg _ _ _)]
    exact min_le_left _ _
  have hA := moving_source_symmDiff hk hs hhaus ht
  have h₁ := hG.sub hA
  have h₂ := hG.add hA
  rw [sub_zero] at h₁
  rw [add_zero] at h₂
  have h (j : ℕ) : |layer (S j) E (t j) - ∫ y in D, weight (S j) (t j) y| ≤
      volume.real (symmDiff (shift (S j) (t j)) (shift K u)) :=
    varying_source_integral_abs_le he hef (shift_measurable (hs j).1.measurableSet _)
      ((shift_volume (hs j).1.measurableSet (t j)).trans_ne (hs j).1.measure_ne_top)
      (shift_measurable hk.1.measurableSet _) hf
      (weight_continuous hn (hs j) _).measurable (weight_nonneg _ _) (fun _ => min_le_left _ _)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le h₁ h₂
    (fun j => by linarith only [(abs_le.mp (h j)).1])
    (fun j => by linarith only [(abs_le.mp (h j)).2])

theorem boundary_tendsto_of_weight {μ : Measure (Model.X n)} [IsFiniteMeasure μ]
    (hn : 1 ≤ n) (hs : ∀ j, Model.body (S j))
    (hw : ∀ y, Tendsto (fun j => weight (S j) (t j) y) atTop (𝓝 (weight K u y))) :
    Tendsto (fun j => boundary (S j) μ (t j)) atTop (𝓝 (boundary K μ u)) := by
  unfold boundary
  refine tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ))
    (fun j => ((weight_continuous hn (hs j) _).pow 2).aestronglyMeasurable) (integrable_const _)
    (fun j => Eventually.of_forall fun y => ?_) (Eventually.of_forall fun y => (hw y).pow 2)
  change ‖weight (S j) (t j) y ^ 2‖ ≤ 1
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  simpa only [one_pow] using pow_le_pow_left₀ (weight_nonneg (S j) (t j) y)
    (show weight (S j) (t j) y ≤ 1 from min_le_left _ _) 2

end Crossing.Contact.Alignment
end
