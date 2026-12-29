module

public import Frontier.EqualityBody
public import Frontier.GlobalDrops

@[expose] public section

/-! General finite convex coercive potentials. The translation conclusion is separate. -/
open Set Filter MeasureTheory Metric LiMath.Analysis
open MeasureTheory.Measure
open scoped Topology ContDiff NNReal ENNReal Pointwise
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K : Set (Model.X n)} {p u x : Model.X n} {r t b : ℝ}
variable {g : Model.X n → ℝ} {v a : ℝ}

variable {E A D : Set (Model.X n)} {y : Model.X n} {ε d B τ : ℝ}
open Crossing.Jacobian Crossing.Alex

/-- No strict convexity of the potential is needed for convexity of *every* minimizer.
The representative is given canonically by the closed hull of the measure support. -/
theorem minimizer_closed_hull (hn : 2 ≤ n) (hv : 0 < v) (hg : Model.potential g)
    (he : Model.minimizer g v E) :
    let S := closure (convexHull ℝ (volume.restrict E).support)
    Model.body S ∧ E =ᵐ[volume] S ∧ Model.minimizer g v S ∧ Model.convexMin g v S := by
  intro S
  obtain ⟨K,hm,_⟩ := exists_convex_min (by omega : 1 ≤ n) hv hg
  have hmin := convex_min_global hn hv hg hm
  have heq : Model.energy g K + (Model.bregman g K E : EReal) = Model.energy g E := by
    rw [minimizer_bregman_zero hn hv hg hm he,EReal.coe_ennreal_zero,add_zero]
    exact le_antisymm (hmin.2.2.2 E he.1) (he.2.2.2 K hmin.1)
  obtain ⟨hs,ha⟩ : Model.body S ∧ E =ᵐ[volume] S :=
    equality_convex_body hn hv hg hm he.1 he.2.1 heq
  have hvol : volume S = ENNReal.ofReal v := (measure_congr ha).symm.trans he.1.2.2
  have henergy : Model.energy g S = Model.energy g E := (energy_congr_ae g ha).symm
  refine ⟨hs,ha,⟨⟨hv,⟨hs.1.measurableSet,?_⟩,hvol⟩,?_⟩,hs,hvol,?_⟩
  · rw [← perimeter_congr_ae ha]
    exact he.1.2.1.2
  · rw [henergy]
    exact he.2
  intro F hF hvF
  by_cases ht : Model.energy g F = ⊤
  · rw [ht]
    exact le_top
  rw [henergy]
  exact he.2.2.2 _ ⟨hv,⟨hF.1.measurableSet,
    perimeter_lt_top_of_energy_lt_top (lt_top_iff_ne_top.mpr ht)⟩,hvF⟩

/-- Euclidean Almgren convexity at all masses and in all dimensions n ≥ 2. -/
theorem general_almgren_convexity (hn : 2 ≤ n) (hv : 0 < v) (hg : Model.potential g) :
    (∃ K, Model.body K ∧ Model.minimizer g v K) ∧
    (∀ E, Model.minimizer g v E → ∃ K, Model.body K ∧ E =ᵐ[volume] K ∧
      Model.minimizer g v K) := by
  obtain ⟨K,hk,hm,_⟩ := exists_global_drops hn hv hg
  refine ⟨⟨K,hk,hm⟩,fun E he => ?_⟩
  obtain ⟨hs,ha,hmin,_⟩ := minimizer_closed_hull hn hv hg he
  exact ⟨_,hs,ha,hmin⟩


end Crossing.Contact
end
