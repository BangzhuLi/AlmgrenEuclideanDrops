import Frontier.LayerWitness
import Frontier.LayerGapAdd
import Frontier.RollingOffset
import Frontier.Jacobian
import Frontier.LayerSurface
import Frontier.GeneralDrops

/-! Pass the selected source result to every minimizing body. For a
noncanonical measurable minimizer use a body representative before
taking the topological frontier. -/
open Set Filter Metric MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian
variable {n : ℕ} {K J E : Set (Model.X n)} {g : Model.X n → ℝ}
  {v C : ℝ} {π : Measure (Model.X n × Model.X n)} {t a : Model.X n}

theorem layer_body_eq_of_ae (hk : Model.body K) (hj : Model.body J)
    (ha : J =ᵐ[volume] K) : J = K := by
  have hv := Measure.restrict_congr_set ha
  have h₁ : ∀ᵐ x ∂volume.restrict J, x ∈ K := by
    rw [hv]
    exact ae_restrict_mem hk.1.measurableSet
  have h₂ : ∀ᵐ x ∂volume.restrict K, x ∈ J := by
    rw [← hv]
    exact ae_restrict_mem hj.1.measurableSet
  have h₃ := body_subset_closure hj.2.1 hj.2.2 h₁
  have h₄ := body_subset_closure hk.2.1 hk.2.2 h₂
  rw [hk.1.isClosed.closure_eq] at h₃
  rw [hj.1.isClosed.closure_eq] at h₄
  exact Subset.antisymm h₃ h₄

theorem LayerWitness.minimizing_add (h : LayerWitness g K E C π t)
    (hn : 2 ≤ n) (hg : Model.potential g)
    (hk : Model.body K) (hm : Model.minimizer g v K)
    (hm' : Model.minimizer g v ((fun x => x+a) '' K))
    (he : Model.adm v E) :
    LayerWitness g ((fun x => x+a) '' K) E C (π.map (layerSourceShift a)) (t-a) :=
  h.add (by omega) hk.1.measurableSet he.2.1 (he.2.2.trans_ne ENNReal.ofReal_ne_top)
    a (minimizing_body_gap_add hn hg hk hm hm' E)

theorem UniformLayer.minimizing_body (h : UniformLayer g K v C)
    (hn : 2 ≤ n) (hg : Model.potential g)
    (hk : Model.body K) (hm : Model.minimizer g v K)
    (hj : Model.body J) (hm' : Model.minimizer g v J) :
    UniformLayer g J v C := by
  obtain ⟨a,ha⟩ := minimizers_translate hn hm.1.1 hg hm hm'
  have heq := layer_body_eq_of_ae (translated_rolling_body hk a) hj ha
  rw [heq] at hm' ⊢
  exact h.add (by omega) hk.1.measurableSet a (minimizing_body_gap_add hn hg hk hm hm')

theorem HasLayerLaw.minimizing_body (h : HasLayerLaw g K v reducedSurface)
    (hn : 2 ≤ n) (hg : Model.potential g)
    (hk : Model.body K) (hm : Model.minimizer g v K)
    (hj : Model.body J) (hm' : Model.minimizer g v J) :
    HasLayerLaw g J v reducedSurface := by
  obtain ⟨C,hC,H⟩ := hasLayerLaw_uniform_iff.mp h
  exact hasLayerLaw_uniform_iff.mpr ⟨C,hC,H.minimizing_body hn hg hk hm hj hm'⟩

end Crossing.Contact
end
