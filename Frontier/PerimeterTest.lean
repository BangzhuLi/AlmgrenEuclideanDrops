module

public import Frontier.Model
public import Frontier.GaussStress
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

@[expose] public section

/-! Compactly supported tests for bounded sets and smooth unit-ball calibration. -/
open Set Filter MeasureTheory LiMath.Analysis
open scoped Topology
noncomputable section
namespace Crossing.Contact
open Crossing.Model
variable {n : ℕ}

theorem divField_eq_traceDiv (V : X n → X n) (x : X n) :
    divField V x = traceDiv V x := by
  rw [traceDiv, LinearMap.trace_eq_matrix_trace ℝ (EuclideanSpace.basisFun (Fin n) ℝ).toBasis]
  apply Fintype.sum_congr
  intro i
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
    OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_apply]
  rfl

/-- The restriction to E sees only points of a measurable open ball containing E. -/
theorem perimeter_test_bounded {E : Set (X n)} (he : Bornology.IsBounded E)
    {V : X n → X n} (hv : ContDiff ℝ 1 V) (hb : ∀ x, ‖V x‖ ≤ 1) :
    ENNReal.ofReal (∫ x in E, traceDiv V x) ≤ perimeter E := by
  obtain ⟨r,hr,hE⟩ := he.subset_ball_lt 0 0
  let b : ContDiffBump (0 : X n) := ⟨r,r+1,hr,lt_add_one _⟩
  let U := fun x => b x • V x
  have ht : test U univ := by
    refine ⟨b.contDiff.smul hv, b.hasCompactSupport.smul_right, subset_univ _, ?_⟩
    intro x
    rw [show U x = b x • V x from rfl, norm_smul, Real.norm_eq_abs, abs_of_nonneg b.nonneg]
    exact (mul_le_of_le_one_left (norm_nonneg _) b.le_one).trans (hb _)
  have hball : ∀ᵐ x ∂volume.restrict E, x ∈ Metric.ball (0 : X n) r :=
    ae_mono (Measure.restrict_mono hE le_rfl) (ae_restrict_mem measurableSet_ball)
  have hdiv : traceDiv V =ᵐ[volume.restrict E] divField U := by
    filter_upwards [hball] with x hx
    have hu : U =ᶠ[𝓝 x] V := by
      filter_upwards [b.eventuallyEq_one_of_mem_ball hx] with y hy
      change b y = 1 at hy
      simp only [U,hy,one_smul]
    rw [divField_eq_traceDiv,traceDiv,traceDiv,hu.fderiv_eq]
  rw [integral_congr_ae hdiv]
  exact le_iSup_of_le U (le_iSup_of_le ht le_rfl)

/-- The smooth radial factor fixes the unit sphere and never exceeds the unit ball. -/
theorem calibrate_normal {N : X n → X n} (hn : ContDiff ℝ 1 N) :
    ∃ V : X n → X n, ContDiff ℝ 1 V ∧ (∀ x, ‖V x‖ ≤ 1) ∧
      (∀ x, ‖N x‖ = 1 → V x = N x) := by
  refine ⟨fun x => (2 / (1 + ‖N x‖ ^ 2) : ℝ) • N x, ?_, ?_, ?_⟩
  · exact (contDiff_const.div (contDiff_const.add (hn.norm_sq ℝ)) (by
      intro x
      positivity)).smul hn
  · intro x
    rw [norm_smul,Real.norm_eq_abs, abs_of_pos (by positivity : (0:ℝ) < 2 / (1 + ‖N x‖ ^ 2)),
      div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg (‖N x‖ - 1)]
  · intro x hx
    norm_num [hx]

end Crossing.Contact
end
