import Crossing.Papers.EuclideanLayerSurface
import Frontier.LayerEveryBody

/-! Paper I, Corollary 11.2. One constant works for all minimizing bodies. -/
open Set Filter Metric MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace Crossing.Papers.EuclideanDrops
open Crossing.Contact
variable {n : ℕ} {g : Model.X n → ℝ} {v : ℝ}

/-- The constant is chosen before both the minimizing body and the target. -/
theorem limiting_layer_all_bodies (hn : 2 ≤ n) (hv : 0 < v) (hg : Model.potential g) :
    ∃ C : ℝ, 0 < C ∧ ∀ J : Set (Model.X n), Model.body J →
      Model.minimizer g v J → UniformLayer g J v C := by
  obtain ⟨k,hk,S,χ,K,R,hs,hm,hl,h⟩ := limiting_layer_surface hn hv hg
  obtain ⟨C,hC,H⟩ := hasLayerLaw_uniform_iff.mp h
  exact ⟨C,hC,fun _ hj hm' => H.minimizing_body hn hg hs.minimal.1 hm hj hm'⟩

/-- A measurable minimizer is identified only modulo null sets.
The boundary in the estimate is that of its unique body representative. -/
theorem limiting_layer_representatives (hn : 2 ≤ n) (hv : 0 < v) (hg : Model.potential g) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : Set (Model.X n), Model.minimizer g v M →
      ∃! J : Set (Model.X n), Model.body J ∧ M =ᵐ[volume] J ∧
        Model.minimizer g v J ∧ UniformLayer g J v C := by
  obtain ⟨k,hk,S,χ,K,R,hs,hm,hl,h⟩ := limiting_layer_surface hn hv hg
  obtain ⟨C,hC,H⟩ := hasLayerLaw_uniform_iff.mp h
  refine ⟨C,hC,?_⟩
  intro M hM
  obtain ⟨a,ha⟩ := minimizers_translate hn hv hg hm hM
  let J := (fun x => x+a) '' K
  have hMJ : M =ᵐ[volume] J := ha
  have hj : Model.body J := translated_rolling_body hs.minimal.1 a
  have hm' : Model.minimizer g v J := by
    have had : Model.adm v J := by
      refine ⟨hv,⟨hj.1.measurableSet,?_⟩,?_⟩
      · rw [← perimeter_congr_ae hMJ]
        exact hM.1.2.1.2
      rw [← measure_congr hMJ]
      exact hM.1.2.2
    refine ⟨had,?_⟩
    rw [← energy_congr_ae g hMJ]
    exact hM.2
  refine ⟨J,⟨hj,ha,hm',H.minimizing_body hn hg hs.minimal.1 hm hj hm'⟩,?_⟩
  intro J' hJ'
  exact layer_body_eq_of_ae hj hJ'.1 (hJ'.2.1.symm.trans ha)

end Crossing.Papers.EuclideanDrops
end
