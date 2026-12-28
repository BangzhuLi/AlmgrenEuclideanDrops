import Frontier.TraceMollScaled
import Mathlib.MeasureTheory.Integral.Prod

/-! Tonelli on a window of finite trace mass, without assuming the
zero extension of the trace to be locally finite at the edge. -/
open Set MeasureTheory Filter Metric
open scoped NNReal ENNReal Topology
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {k ζ : Model.X n → ℝ} {r : ℝ}
  {m : Measure (Model.X n)} {V E : Set (Model.X n)} {y : Model.X n}

theorem measurable_weight_kernel_integral (hk : Continuous k) (hζ : Continuous ζ)
    (E : Set (Model.X n)) (r : ℝ) :
    Measurable (fun x => ∫ y in E, ζ y * (k (r⁻¹ • (y-x)) / r^n)) := by
  have h : Continuous (fun p : Model.X n × Model.X n =>
      ζ p.1 * (k (r⁻¹ • (p.1-p.2)) / r^n)) := by fun_prop
  exact (h.stronglyMeasurable.integral_prod_left' (μ := volume.restrict E)).measurable

theorem integrable_scaled_kernel (hk : Continuous k)
    (hs : Function.support k ⊆ ball 0 1) (hr : 0 < r)
    (hV : m V < ⊤) (hy : closedBall y r ⊆ V) :
    Integrable (fun x => k (r⁻¹ • (y-x)) / r^n) m := by
  let f := fun x => k (r⁻¹ • (y-x)) / r^n
  have hc : Continuous f := by unfold f; fun_prop
  have hsup : Function.support f ⊆ closedBall y r := by
    intro x hx
    have h₀ : k (r⁻¹ • (y-x)) ≠ 0 := fun e => hx (by simp [f,e])
    have h₁ := mem_ball_zero_iff.mp (hs h₀)
    rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hr,inv_mul_lt_iff₀ hr,mul_one] at h₁
    rw [mem_closedBall,dist_comm,dist_eq_norm]
    exact h₁.le
  obtain ⟨B,hB⟩ := (isCompact_closedBall y r).exists_bound_of_continuousOn hc.continuousOn
  have hi : IntegrableOn (fun _ => B) (closedBall y r) m :=
    integrableOn_const ((measure_mono hy).trans_lt hV).ne
  have hj : IntegrableOn f (closedBall y r) m :=
    hi.mono' hc.aestronglyMeasurable ((ae_restrict_mem measurableSet_closedBall).mono hB)
  change Integrable f m
  rw [← indicator_eq_self.mpr hsup]
  exact (integrable_indicator_iff measurableSet_closedBall).mpr hj

theorem lintegral_weight_kernel_swap [SFinite m]
    (hk : Continuous k) (hs : Function.support k ⊆ ball 0 1) (hp : ∀ z, 0 ≤ k z)
    (hζ : Continuous ζ) (hc : HasCompactSupport ζ) (hn : ∀ z, 0 ≤ ζ z)
    (hr : 0 < r) (hV : m V < ⊤) (hS : ∀ y ∈ tsupport ζ, closedBall y r ⊆ V)
    (E : Set (Model.X n)) :
    (∫⁻ y in E, ENNReal.ofReal (ζ y * ∫ x, k (r⁻¹ • (y-x)) / r^n ∂m)) =
      ∫⁻ x, ENNReal.ofReal (∫ y in E, ζ y * (k (r⁻¹ • (y-x)) / r^n)) ∂m := by
  let T := fun y x => ζ y * (k (r⁻¹ • (y-x)) / r^n)
  have ht (y x) : 0 ≤ T y x := mul_nonneg (hn _) (div_nonneg (hp _) (pow_nonneg hr.le _))
  have hm : Continuous (Function.uncurry T) := by
    change Continuous (fun p : Model.X n × Model.X n =>
      ζ p.1 * (k (r⁻¹ • (p.1-p.2)) / r^n))
    fun_prop
  have hu : Measurable (Function.uncurry (fun y x => ENNReal.ofReal (T y x))) :=
    hm.measurable.ennreal_ofReal
  calc
    _ = ∫⁻ y in E, ∫⁻ x, ENNReal.ofReal (T y x) ∂m := by
      refine lintegral_congr fun y => ?_
      by_cases hy : y ∈ tsupport ζ
      · have hi : Integrable (T y) m :=
          (integrable_scaled_kernel hk hs hr hV (hS y hy)).const_mul (ζ y)
        rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ (ht y))]
        simp only [T,integral_const_mul]
      simp [T,image_eq_zero_of_notMem_tsupport hy]
    _ = ∫⁻ x, (∫⁻ y in E, ENNReal.ofReal (T y x)) ∂m :=
      lintegral_lintegral_swap (μ := volume.restrict E) (ν := m) hu.aemeasurable
    _ = _ := by
      refine lintegral_congr fun x => ?_
      have hi : Integrable (fun y => T y x) volume :=
        (hζ.mul (show Continuous (fun y => k (r⁻¹ • (y-x)) / r^n) by fun_prop)
          ).integrable_of_hasCompactSupport hc.mul_right
      exact (ofReal_integral_eq_lintegral_ofReal (hi.integrableOn (s := E))
        (ae_of_all _ (fun y => ht y x))).symm

end Crossing.Contact
end
