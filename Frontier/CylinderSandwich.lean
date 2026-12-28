import Frontier.GoodCylinder
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-! Tangential and normal bump functions chosen independently of the
centre and scale. The two cutoffs squeeze the closed-ball indicator. -/

open Set Filter Metric MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {v : Model.X n} {δ : ℝ}

theorem goodCylinder_bumps (hv : ‖v‖ = 1) (f : ContDiffBump (0 : tangentSpace v))
    (ψ : ContDiffBump (0 : ℝ)) (hf : f.rOut ≤ 2) (hψ : ψ.rOut ≤ 2) :
    GoodCylinder hv f ψ := by
  refine ⟨f.contDiff,ψ.contDiff,f.hasCompactSupport,ψ.hasCompactSupport,
    fun _ => ⟨f.nonneg,f.le_one⟩,fun _ => ⟨ψ.nonneg,ψ.le_one⟩,
    ?_,?_,ψ.rIn,ψ.rIn_pos,?_⟩
  · intro u hu
    exact f.zero_of_le_dist (by rw [dist_zero_right]; exact hf.trans hu)
  · intro t ht
    exact ψ.zero_of_le_dist (by rw [dist_zero_right,Real.norm_eq_abs]; exact hψ.trans ht)
  · intro t ht
    apply ψ.one_of_mem_closedBall
    rwa [mem_closedBall,dist_zero_right,Real.norm_eq_abs]

theorem exists_upper_cylinder (hv : ‖v‖ = 1) (hδ : 0 < δ) (hq : δ < 1/4) :
    ∃ (f : tangentSpace v → ℝ) (ψ : ℝ → ℝ), GoodCylinder hv f ψ ∧
      (∫ z, f z) ≤ volume.real (closedBall (0 : tangentSpace v) (1+δ)) ∧
      ∀ (x : Model.X n) {r : ℝ}, 0 < r → ∀ y,
        (closedBall x r).indicator (fun _ => (1:ℝ)) y ≤ cylinderCutoff hv x r f ψ y := by
  let f : ContDiffBump (0 : tangentSpace v) := ⟨1,1+δ,zero_lt_one,by linarith⟩
  let ψ : ContDiffBump (0 : ℝ) := ⟨1,2,zero_lt_one,one_lt_two⟩
  have g := goodCylinder_bumps hv f ψ (show 1+δ ≤ 2 by linarith) le_rfl
  refine ⟨f,ψ,g,?_,?_⟩
  · have hi := g.hf.continuous.integrable_of_hasCompactSupport (μ := volume) g.hfc
    have hz (z) (hz : z ∉ closedBall (0 : tangentSpace v) (1+δ)) : f z = 0 :=
      f.zero_of_le_dist (lt_of_not_ge (mt mem_closedBall.mpr hz)).le
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz,← setIntegral_one_eq_measureReal]
    exact setIntegral_mono_on hi.integrableOn (integrableOn_const measure_closedBall_lt_top.ne)
      measurableSet_closedBall fun z _ => f.le_one
  · intro x r hr y
    by_cases hy : y ∈ closedBall x r
    · have hxy : ‖y-x‖ ≤ r := by simpa only [mem_closedBall,dist_eq_norm] using hy
      have hu : f (r⁻¹ • chartCoordinate hv (y-x)) = 1 := by
        apply f.one_of_mem_closedBall
        rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hr),inv_mul_le_iff₀ hr,show f.rIn = 1 from rfl,mul_one]
        exact (le_of_sq_le_sq (P_contract_sq hv (y-x)) (norm_nonneg _)).trans hxy
      have ht : ψ (r⁻¹ * inner ℝ v (y-x)) = 1 := by
        apply ψ.one_of_mem_closedBall
        rw [mem_closedBall,dist_zero_right,Real.norm_eq_abs,abs_mul,
          abs_of_pos (inv_pos.mpr hr),inv_mul_le_iff₀ hr,show ψ.rIn = 1 from rfl,mul_one]
        exact (abs_real_inner_le_norm v (y-x)).trans (by rw [hv,one_mul]; exact hxy)
      rw [indicator_of_mem hy,cylinderCutoff,hu,ht,one_mul]
    · rw [indicator_of_notMem hy]
      exact (g.range x r y).1

theorem exists_lower_cylinder (hv : ‖v‖ = 1) (hδ : 0 < δ) (hq : δ < 1/4) :
    ∃ (f : tangentSpace v → ℝ) (ψ : ℝ → ℝ), GoodCylinder hv f ψ ∧
      volume.real (closedBall (0 : tangentSpace v) (1-2*δ)) ≤ (∫ z, f z) ∧
      ∀ (x : Model.X n) {r : ℝ}, 0 < r → ∀ y,
        cylinderCutoff hv x r f ψ y ≤ (closedBall x r).indicator (fun _ => (1:ℝ)) y := by
  let f : ContDiffBump (0 : tangentSpace v) := ⟨1-2*δ,1-δ,by linarith,by linarith⟩
  let ψ : ContDiffBump (0 : ℝ) := ⟨δ/2,δ,half_pos hδ,half_lt_self hδ⟩
  have g := goodCylinder_bumps hv f ψ (show 1-δ ≤ 2 by linarith) (show δ ≤ 2 by linarith)
  refine ⟨f,ψ,g,?_,?_⟩
  · have hi := g.hf.continuous.integrable_of_hasCompactSupport (μ := volume) g.hfc
    rw [← setIntegral_one_eq_measureReal]
    refine le_trans ?_ (setIntegral_le_integral (s := closedBall (0 : tangentSpace v) (1-2*δ))
      hi (ae_of_all _ f.nonneg'))
    exact (setIntegral_congr_fun measurableSet_closedBall fun z hz =>
      (f.one_of_mem_closedBall hz).symm).le
  · intro x r hr y
    by_cases hy : y ∈ closedBall x r
    · rw [indicator_of_mem hy]
      exact (g.range x r y).2
    rw [indicator_of_notMem hy,cylinderCutoff]
    by_cases hu : 1-δ ≤ ‖r⁻¹ • chartCoordinate hv (y-x)‖
    · have hz : f (r⁻¹ • chartCoordinate hv (y-x)) = 0 :=
        f.zero_of_le_dist (by rw [dist_zero_right]; exact hu)
      rw [hz,zero_mul]
    · have hr' : 1 < r⁻¹ * dist y x := by
        rw [lt_inv_mul_iff₀ hr,mul_one]
        exact lt_of_not_ge (mt mem_closedBall.mpr hy)
      have hz : ψ (r⁻¹ * inner ℝ v (y-x)) = 0 := by
        apply ψ.zero_of_le_dist
        rw [dist_zero_right,Real.norm_eq_abs]
        change δ ≤ _
        linarith only [lt_of_not_ge hu,hr',dist_le_cylinder_sum hv x y hr]
      rw [hz,mul_zero]

end Crossing.Contact
end
