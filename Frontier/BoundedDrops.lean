module

public import Frontier.TranslationEquality
public import Frontier.SquareCost

@[expose] public section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K E : Set (Model.X n)} {g : Model.X n → ℝ} {a m : ℝ} {π : Measure (Model.X n × Model.X n)}

/-- A strictly positive Hessian lower bound yields strict convexity. -/
theorem uniform_strict_convex (h : Model.uniform g m) : StrictConvexOn ℝ univ g := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ hxy r s hr hs hrs
  let z := r • x + s • y
  have hz : r * inner ℝ (gradient g z) (x-z) + s * inner ℝ (gradient g z) (y-z) = 0 := by
    rw [← inner_smul_right, ← inner_smul_right, ← inner_add_right, smul_sub, smul_sub,
      sub_add_sub_comm, ← add_smul, hrs, one_smul, show r • x + s • y = z from rfl,
      sub_self, inner_zero_right]
  have hm : 0 < m / 2 := half_pos h.1
  have ht : 0 < r * (m/2 * ‖x-z‖ ^ 2) + s * (m/2 * ‖y-z‖ ^ 2) := by
    by_cases he : x = z
    · have hy : 0 < ‖y-z‖ := norm_sub_pos_iff.mpr (by rw [← he]; exact hxy.symm)
      positivity
    · have hx := norm_sub_pos_iff.mpr he
      positivity
  have hx := mul_le_mul_of_nonneg_left (uniform_support h z x) hr.le
  have hy := mul_le_mul_of_nonneg_left (uniform_support h z y) hs.le
  simp only [Model.linearCost] at hx hy
  change g z < r * g x + s * g y
  linarith only [hx, hy, hz, ht, congrArg (· * g z) hrs]

/-- An actual Bregman plan and the infimal bound, with no lower bound
on g required as input. A fixed stationary body works simultaneously for
every bounded finite-perimeter competitor. -/
theorem stationary_energy_comparison (hn : 1 ≤ n) (hg : ContDiff ℝ 2 g)
    (hc : ConvexOn ℝ univ g) (h : StationaryGeometry g K a)
    (hbE : Bornology.IsBounded E) (he : Model.finitePerimeter E) (hm : volume E = volume K) :
    (∃ π, Model.coupling K E π ∧ Integrable (bregmanCost g) π ∧
      Model.energy g K + ((∫ z, bregmanCost g z ∂π : ℝ) : EReal) ≤ Model.energy g E) ∧
    Model.energy g K + (Model.bregman g K E : EReal) ≤ Model.energy g E ∧
    Model.energy g K ≤ Model.energy g E ∧
    (StrictConvexOn ℝ univ g → Model.energy g E = Model.energy g K → E =ᵐ[volume] K) := by
  obtain ⟨π,hπ,hi,hp,hi',hs⟩ := stationary_bregman_plan hn hg hc
    (stationary_bddBelow hn hg hc h) h hbE he hm
  exact ⟨⟨π,hπ,hi,hp⟩,hi',
    (le_add_of_nonneg_right (EReal.coe_ennreal_nonneg _)).trans hi',fun s e => hs s e.le⟩

/-- The squared cost uses the full mass, with no probability normalization. -/
theorem uniform_stationary_comparison (hn : 1 ≤ n) (hg : Model.uniform g m)
    (h : StationaryGeometry g K a) (hbE : Bornology.IsBounded E)
    (he : Model.finitePerimeter E) (hm : volume E = volume K) :
    Model.energy g K + ((ENNReal.ofReal (m / 2) * Model.squareCost K E : ℝ≥0∞) : EReal) ≤
      Model.energy g E ∧
    (Model.energy g E = Model.energy g K → E =ᵐ[volume] K) := by
  obtain ⟨_,hb,_,hs⟩ := stationary_energy_comparison hn
    (hg.2.1.of_le (by decide)) (uniform_convex hg) h hbE he hm
  exact ⟨(add_le_add le_rfl (EReal.coe_ennreal_le_coe_ennreal_iff.mpr
    (squareCost_le_bregman hg K E))).trans hb, hs (uniform_strict_convex hg)⟩

end Crossing.Contact
end
