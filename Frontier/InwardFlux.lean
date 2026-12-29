module

public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

@[expose] public section

open Set Filter MeasureTheory MeasureTheory.Measure
open scoped NNReal ENNReal Topology
noncomputable section
namespace Crossing.Contact

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X]

/-- The determinant is C¹ as a function of the endomorphism, using any
finite basis. This gives locally uniform Lipschitz bounds on perturbations. -/
theorem contDiff_det_end (X : Type*) [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] : ContDiff ℝ 1 (fun D : X →L[ℝ] X => D.det) := by
  classical
  let b := Module.finBasis ℝ X
  let M := fun D : X →L[ℝ] X => LinearMap.toMatrix b b D.toLinearMap
  have hm (i j) : ContDiff ℝ 1 (fun D => M D i j) := by
    simp only [M, LinearMap.toMatrix_apply]
    exact (b.coord i).toContinuousLinearMap.contDiff.comp
      (contDiff_id.clm_apply contDiff_const)
  have hprod (σ : Equiv.Perm (Fin (Module.finrank ℝ X))) (s : Finset (Fin (Module.finrank ℝ X))) :
      ContDiff ℝ 1 (fun D => ∏ i ∈ s, M D (σ i) i) := by
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.prod_empty] using (contDiff_const (c := (1 : ℝ)) :
        ContDiff ℝ 1 (fun _ : X →L[ℝ] X => (1 : ℝ)))
    | @insert j s hj ih =>
      simp only [Finset.prod_insert hj]
      exact (hm _ _).mul ih
  have he (D : X →L[ℝ] X) : D.det = (M D).det := (LinearMap.det_toMatrix b _).symm
  simp only [he, Matrix.det_apply']
  exact ContDiff.sum fun σ _ => contDiff_const.mul (hprod σ _)

/-- The first variation of the signed volume factor at the identity. -/
theorem deriv_det_identity (D : X →L[ℝ] X) :
    HasDerivAt (fun t : ℝ => ((1 : X →L[ℝ] X) + t • D).det)
      (LinearMap.trace ℝ X D.toLinearMap) 0 := by
  classical
  let b := Module.finBasis ℝ X
  let M := LinearMap.toMatrix b b D.toLinearMap
  let P : Polynomial ℝ := (Matrix.det (1 + (Polynomial.X : Polynomial ℝ) •
    M.map Polynomial.C)).divX.divX
  have he : (fun t : ℝ => ((1 : X →L[ℝ] X) + t • D).det) =
      fun t => 1 + M.trace * t + P.eval t * t^2 := by
    funext t
    change LinearMap.det ((1 : Module.End ℝ X) + t • D.toLinearMap) = _
    rw [← LinearMap.det_toMatrix b, map_add, map_smul, LinearMap.toMatrix_one]
    exact Matrix.det_one_add_smul t M
  rw [he, LinearMap.trace_eq_matrix_trace ℝ b]
  have hid := hasDerivAt_id' (0 : ℝ)
  have h₁ := (hid.const_mul M.trace).const_add 1
  have h₂ := (P.hasDerivAt 0).mul (hid.pow 2)
  simpa [Pi.mul_apply, Pi.pow_apply, M] using! h₁.add h₂

private theorem det_eq_one_id (X : Type*) [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] : (1 : X →L[ℝ] X).det = 1 :=
  show LinearMap.det (1 : Module.End ℝ X) = 1 from map_one _

theorem tendsto_det_quotient (D : X →L[ℝ] X) :
    Tendsto (fun t : ℝ => t⁻¹ * (((1 : X →L[ℝ] X) + t • D).det - 1))
      (𝓝[>] 0) (𝓝 (LinearMap.trace ℝ X D.toLinearMap)) := by
  simpa only [zero_add, zero_smul, add_zero, det_eq_one_id, smul_eq_mul] using
    (deriv_det_identity D).tendsto_slope_zero_right

variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [μ.IsAddHaarMeasure]
    {K : Set X} {W : X → X}

/-- Integrate the first variation of the signed determinant. The slopes
are dominated by a common Lipschitz constant on a compact parameter set. -/
theorem inward_det_quotient_limit (hk : IsCompact K) {D : X → X →L[ℝ] X}
    (hd : Continuous D) :
    Tendsto (fun t : ℝ => ∫ x in K, t⁻¹ * (((1 : X →L[ℝ] X) + t • D x).det - 1) ∂μ)
      (𝓝[>] 0) (𝓝 (∫ x in K, LinearMap.trace ℝ X (D x).toLinearMap ∂μ)) := by
  let G := fun z : ℝ × (X →L[ℝ] X) => ((1 : X →L[ℝ] X) + z.1 • z.2).det
  have hg : ContDiff ℝ 1 G :=
    (contDiff_det_end X).comp (contDiff_const.add (contDiff_fst.smul contDiff_snd))
  have hc : IsCompact ((Icc (0 : ℝ) 1) ×ˢ (D '' K)) :=
    isCompact_Icc.prod (hk.image hd)
  obtain ⟨L,hL⟩ := hg.locallyLipschitz.locallyLipschitzOn.exists_lipschitzOnWith_of_compact hc
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => (L : ℝ)) ?_ ?_
    (integrableOn_const hk.measure_lt_top.ne) (Eventually.of_forall fun x => tendsto_det_quotient (D x))
  · refine Eventually.of_forall fun t => Continuous.aestronglyMeasurable ?_
    exact continuous_const.mul ((hg.continuous.comp (continuous_const.prodMk hd)).sub continuous_const)
  · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
    filter_upwards [ae_restrict_mem hk.measurableSet] with x hx
    have h := hL.dist_le_mul (t,D x) ⟨⟨ht.1.le,ht.2.le⟩,x,hx,rfl⟩
        (0,D x) ⟨⟨le_rfl,zero_le_one⟩,x,hx,rfl⟩
    rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_zero_right,
      Real.norm_of_nonneg ht.1.le, dist_eq_norm] at h
    simp only [G, zero_smul, add_zero, det_eq_one_id] at h
    rw [norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr ht.1.le), inv_mul_le_iff₀ ht.1,
      mul_comm t]
    exact h

omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] in
private theorem small_injective {L : ℝ≥0} (hl : LipschitzOnWith L W K) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, InjOn (fun x => x + t • W x) K := by
  have ht : ∀ᶠ t : ℝ in 𝓝[>] 0, t * (L : ℝ) < 1 :=
    ((continuousAt_id.mul continuousAt_const).eventually_lt continuousAt_const
      (by simp : (0 : ℝ) * (L : ℝ) < 1)).filter_mono nhdsWithin_le_nhds
  filter_upwards [ht,self_mem_nhdsWithin] with t ht ht'
  have ht0 : 0 < t := ht'
  intro x hx y hy heq
  by_contra hn
  have hxy : 0 < dist x y := dist_pos.mpr hn
  have he : x - y = t • (W y - W x) := by
    rw [smul_sub]
    exact sub_eq_sub_iff_add_eq_add.mpr (heq.trans (add_comm _ _))
  have hdist : dist x y = t * dist (W y) (W x) := by
    rw [dist_eq_norm, he, norm_smul, Real.norm_of_nonneg ht0.le, dist_eq_norm]
  have hb := hl.dist_le_mul y hy x hx
  rw [dist_comm y x] at hb
  exact (lt_irrefl (dist x y)) (calc
    dist x y = _ := hdist
    _ ≤ t * ((L : ℝ) * dist x y) := mul_le_mul_of_nonneg_left hb ht0.le
    _ = t * (L : ℝ) * dist x y := (mul_assoc _ _ _).symm
    _ < dist x y := mul_lt_of_lt_one_left hxy ht)

/-- Signed Jacobian inequality for one injective inward perturbation.
Using the absolute value only for change of variables avoids any
orientation assumption. -/
private theorem inward_det_le (hk : IsCompact K) (hw : ContDiff ℝ 1 W) {t : ℝ}
    (hm : MapsTo (fun x => x + t • W x) K K)
    (hi : InjOn (fun x => x + t • W x) K) :
    (∫ x in K, ((1 : X →L[ℝ] X) + t • fderiv ℝ W x).det ∂μ) ≤ μ.real K := by
  let F : X → X := fun x => x + t • W x
  let A := fun x => (1 : X →L[ℝ] X) + t • fderiv ℝ W x
  have hd (x) (_ : x ∈ K) : HasFDerivWithinAt F (A x) K x :=
    ((hasFDerivAt_id (𝕜 := ℝ) x).add
      (((hw.differentiable one_ne_zero) x).hasFDerivAt.const_smul t)).hasFDerivWithinAt
  have ha : Continuous (fun x => (A x).det) := (contDiff_det_end X).continuous.comp
    (continuous_const.add ((hw.continuous_fderiv one_ne_zero).const_smul t))
  have he := integral_image_eq_integral_abs_det_fderiv_smul μ hk.measurableSet hd hi
    (fun _ => (1 : ℝ))
  simp only [setIntegral_const, smul_eq_mul, mul_one] at he
  calc
    _ ≤ ∫ x in K, |(A x).det| ∂μ := integral_mono
      (ha.continuousOn.integrableOn_compact hk) (ha.abs.continuousOn.integrableOn_compact hk)
      (fun x => le_abs_self _)
    _ = μ.real (F '' K) := he.symm
    _ ≤ μ.real K := measureReal_mono hm.image_subset hk.measure_lt_top.ne

/-- An inward variation has nonpositive integrated divergence.
No boundary regularity, convexity or nonempty interior is required. -/
theorem inward_flux (hk : IsCompact K) (hw : ContDiff ℝ 1 W)
    (hm : ∀ᶠ t : ℝ in 𝓝[>] 0, MapsTo (fun x => x + t • W x) K K) :
    (∫ x in K, LinearMap.trace ℝ X (fderiv ℝ W x).toLinearMap ∂μ) ≤ 0 := by
  obtain ⟨L,hL⟩ := hw.locallyLipschitz.locallyLipschitzOn.exists_lipschitzOnWith_of_compact hk
  have hd := hw.continuous_fderiv one_ne_zero
  refine le_of_tendsto (inward_det_quotient_limit (μ := μ) hk hd) ?_
  filter_upwards [hm, small_injective hL, self_mem_nhdsWithin] with t ht hi ht'
  have ht0 : 0 < t := ht'
  have hc : Continuous (fun x => ((1 : X →L[ℝ] X) + t • fderiv ℝ W x).det) :=
    (contDiff_det_end X).continuous.comp (continuous_const.add (hd.const_smul t))
  have hconst : IntegrableOn (fun _ => (1 : ℝ)) K μ := integrableOn_const hk.measure_lt_top.ne
  rw [integral_const_mul, integral_sub (hc.continuousOn.integrableOn_compact hk) hconst,
    setIntegral_const, smul_eq_mul, mul_one]
  exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr ht0.le)
    (sub_nonpos.mpr (inward_det_le hk hw ht hi))

end Crossing.Contact
end
