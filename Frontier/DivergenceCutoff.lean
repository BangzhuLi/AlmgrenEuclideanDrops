import Frontier.PerimeterMeasure

/-! A translated and dilated smooth cutoff in a constant direction. -/

open Set Filter MeasureTheory Metric LiMath.Analysis
open scoped Topology NNReal ENNReal
noncomputable section
namespace Crossing.Contact

variable {n : ℕ}

/-- With the same constant for all centres, unit directions, radii and sets,
the divergence of the cutoff field has the surface-order integral bound. -/
theorem exists_divergence_cutoff (hn : 1 ≤ n) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (x v : Model.X n), ‖v‖ = 1 → ∀ r : ℝ, 0 < r →
      ∃ f : Model.X n → ℝ, Continuous f ∧ (∀ y, 0 ≤ f y ∧ f y ≤ 1) ∧
        (∀ y ∈ closedBall x r, f y = 1) ∧
        (∀ y ∉ closedBall x (2*r), f y = 0) ∧
        Model.test (fun y => f y • v) univ ∧
        ∀ E : Set (Model.X n),
          (∫ y in E, traceDiv (fun z => f z • v) y) ≤ A * r^(n-1) := by
  let b : ContDiffBump (0 : Model.X n) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  have hb : ContDiff ℝ 1 b := b.contDiff
  obtain ⟨L, hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport b.hasCompactSupport hb one_ne_zero
  let M := volume.real (closedBall (0 : Model.X n) 2)
  have hM : 0 ≤ M := ENNReal.toReal_nonneg
  refine ⟨M * L, mul_nonneg hM L.coe_nonneg, ?_⟩
  intro x v hv r hr
  let τ : Model.X n → Model.X n := fun y => r⁻¹ • (y - x)
  let f : Model.X n → ℝ := fun y => b (τ y)
  have hτ : ContDiff ℝ 1 τ := by unfold τ; fun_prop
  have hf : ContDiff ℝ 1 f := hb.comp hτ
  have hdist (y : Model.X n) : dist (τ y) 0 = r⁻¹ * dist y x := by
    rw [dist_zero_right, show τ y = r⁻¹ • (y - x) from rfl, norm_smul,
      Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr), dist_eq_norm]
  have hin (y) (hy : y ∈ closedBall x r) : f y = 1 := by
    apply b.one_of_mem_closedBall
    rw [mem_closedBall, hdist]
    exact (inv_mul_le_iff₀ hr).mpr (by simpa only [show b.rIn = 1 from rfl, mul_one] using mem_closedBall.mp hy)
  have hout (y) (hy : y ∉ closedBall x (2*r)) : f y = 0 := by
    apply b.zero_of_le_dist
    rw [hdist]
    exact (le_inv_mul_iff₀ hr).mpr (by
      rw [show b.rOut = 2 from rfl, mul_comm]
      exact (lt_of_not_ge (mt mem_closedBall.mpr hy)).le)
  have hc := HasCompactSupport.intro (isCompact_closedBall x (2*r)) hout
  refine ⟨f, hf.continuous, fun y => ⟨b.nonneg, b.le_one⟩, hin, hout, ?_, ?_⟩
  · refine ⟨hf.smul contDiff_const, hc.smul_right (f' := fun _ => v), subset_univ _, ?_⟩
    intro y
    rw [norm_smul, hv, mul_one, Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ f y from b.nonneg)]
    exact b.le_one
  let B := closedBall x (2*r)
  have hB : MeasurableSet B := measurableSet_closedBall
  have hLip : LipschitzWith (L * (r⁻¹).toNNReal) f := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro y z
    refine (hL.dist_le_mul (τ y) (τ z)).trans ?_
    unfold τ
    rw [dist_smul₀, dist_sub_right, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr),
      NNReal.coe_mul, Real.coe_toNNReal _ (inv_pos.mpr hr).le, mul_assoc]
  let D := traceDiv (fun y => f y • v)
  have hD (y : Model.X n) : D y = fderiv ℝ f y v := by
    unfold D traceDiv
    rw [((hf.differentiable one_ne_zero y).hasFDerivAt.smul_const v).fderiv]
    exact LinearMap.trace_smulRight (fderiv ℝ f y).toLinearMap v
  let g := B.indicator (fun _ => (L : ℝ) * r⁻¹)
  have hgi : Integrable g volume :=
    (integrable_indicator_iff hB).mpr (integrableOn_const measure_closedBall_lt_top.ne)
  have hbound (y : Model.X n) : ‖D y‖ ≤ g y := by
    rw [hD]
    by_cases hy : y ∈ B
    · rw [show g y = (L : ℝ) * r⁻¹ from indicator_of_mem hy _]
      have hm : ‖fderiv ℝ f y‖ ≤ (L : ℝ) * r⁻¹ := by
        simpa only [NNReal.coe_mul, Real.coe_toNNReal _ (inv_pos.mpr hr).le] using
          (norm_fderiv_le_of_lipschitz ℝ (x₀ := y) hLip)
      refine ((fderiv ℝ f y).le_opNorm v).trans ?_
      rwa [hv, mul_one]
    · have heq : f =ᶠ[𝓝 y] fun _ => 0 := by
        filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hy] with z hz
        exact hout z hz
      rw [heq.fderiv_eq, show g y = 0 from indicator_of_notMem hy _]
      simp
  intro E
  calc
    (∫ y in E, D y) ≤ ‖∫ y in E, D y‖ := by rw [Real.norm_eq_abs]; exact le_abs_self _
    _ ≤ ∫ y in E, ‖D y‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ y in E, g y := integral_mono_of_nonneg
      (ae_of_all _ fun _ => norm_nonneg _) hgi.integrableOn (ae_of_all _ hbound)
    _ ≤ ∫ y, g y := setIntegral_le_integral hgi
      (ae_of_all _ fun y => (norm_nonneg _).trans (hbound y))
    _ = volume.real B * ((L : ℝ) * r⁻¹) := by
      unfold g
      rw [integral_indicator hB, setIntegral_const, smul_eq_mul]
    _ = M * L * r ^ (n-1) := by
      have hvol : volume.real B = r^n * M := by
        unfold B M
        rw [measureReal_def, mul_comm (2 : ℝ), Measure.addHaar_closedBall_mul_of_pos volume x hr 2,
          ENNReal.toReal_mul]
        change (ENNReal.ofReal (r ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))).toReal *
          _ = r^n * _
        rw [finrank_euclideanSpace_fin, ENNReal.toReal_ofReal (pow_nonneg hr.le n)]
        rfl
      have hp : r^n = r^(n-1) * r := by rw [← pow_succ, Nat.sub_add_cancel hn]
      rw [hvol, hp]
      field_simp

end Crossing.Contact
end
