module

public import Frontier.GeometricGauss
public import Frontier.EnergyBridge
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

@[expose] public section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K E : Set (Model.X n)} {g : Model.X n → ℝ} {a m : ℝ} {π : Measure (Model.X n × Model.X n)}

open Metric MeasureTheory.Measure

theorem radius_of_mass (hn : 1 ≤ n) {v : ℝ} (hv : 0 < v) :
    ∃ r : ℝ, 0 < r ∧ volume (closedBall (0 : Model.X n) r) = ENNReal.ofReal v := by
  let V := volume (closedBall (0 : Model.X n) 1)
  have hf : V ≠ ⊤ := measure_closedBall_lt_top.ne
  have ht : 0 < V.toReal := ENNReal.toReal_pos
    (measure_closedBall_pos volume 0 zero_lt_one).ne' hf
  have hc := div_pos hv ht
  let r := (v / V.toReal) ^ (n : ℝ)⁻¹
  have hr : 0 < r := Real.rpow_pos_of_pos hc _
  have hnr : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have he : r ^ n = v / V.toReal := by
    unfold r
    rw [← Real.rpow_mul_natCast hc.le, inv_mul_cancel₀ hnr, Real.rpow_one]
  refine ⟨r,hr,?_⟩
  rw [addHaar_closedBall' volume _ hr.le]
  change ENNReal.ofReal (r ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) * V = _
  rw [finrank_euclideanSpace_fin, he, ← ENNReal.ofReal_toReal hf, ENNReal.toReal_ofReal ht.le,
    ← ENNReal.ofReal_mul hc.le, div_mul_cancel₀ _ ht.ne']

theorem closedBall_finite_perimeter {r : ℝ} (hr : 0 < r) :
    Model.finitePerimeter (closedBall (0 : Model.X n) r) := by
  let K := closedBall (0 : Model.X n) r
  have hk : Model.body K := ⟨isCompact_closedBall _ _,convex_closedBall _ _,
    ⟨0,ball_subset_interior_closedBall (mem_ball_self hr)⟩⟩
  let V : Model.X n → Model.X n := fun x => r⁻¹ • x
  have hv : ContDiff ℝ 1 V := by unfold V; fun_prop
  have ho : ∀ y w, Outer K y w → V y = w := by
    rintro y w ⟨hy,hw,h⟩
    have hy' : ‖y‖ ≤ r := by simpa [K,mem_closedBall] using hy
    have hz := h (r • w) (by simp [K,mem_closedBall,norm_smul,hw,abs_of_pos hr])
    rw [inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hw] at hz
    have he : ‖r • w - y‖ ^ 2 = 0 := by
      have he' := sq_nonneg ‖r • w - y‖
      refine le_antisymm ?_ he'
      rw [norm_sub_sq_real,norm_smul,Real.norm_eq_abs,abs_of_pos hr,hw,real_inner_smul_left]
      nlinarith [mul_nonneg hr.le (show 0 ≤ inner ℝ w y - r by linarith),norm_nonneg y]
    have hyw := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp he))
    unfold V
    rw [← hyw,inv_smul_smul₀ hr.ne']
  obtain ⟨σ,hf,_,_,_,he⟩ := geometric_gauss hk hv ho
  exact ⟨hk.1.measurableSet,he.trans_lt (measure_lt_top _ _)⟩

/-- Nonempty finite-energy class for the convex minimization problem. -/
theorem exists_convex_competitor (hn : 1 ≤ n) {v : ℝ} (hv : 0 < v) (hg : Model.potential g) :
    ∃ K, Model.body K ∧ volume K = ENNReal.ofReal v ∧ Model.finitePerimeter K ∧
      ∃ c : ℝ, Model.energy g K = (c : EReal) := by
  obtain ⟨r,hr,hv'⟩ := radius_of_mass hn hv
  have hk : Model.body (closedBall (0 : Model.X n) r) :=
    ⟨isCompact_closedBall _ _,convex_closedBall _ _,
      ⟨0,ball_subset_interior_closedBall (mem_ball_self hr)⟩⟩
  have hf := closedBall_finite_perimeter (n := n) hr
  exact ⟨_,hk,hv',hf,_,energy_eq_real_bounded hf hk.1.isBounded hg⟩

end Crossing.Contact
end
