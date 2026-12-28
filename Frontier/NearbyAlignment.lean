import Frontier.AlignmentFamily
import Frontier.NearbyGraph

/-! Paper I 11.1. The regularized graph supplies its own perimeter bound.
The only input on the spatial measure is its true total mass. -/
open Set Filter MeasureTheory Metric
open scoped Topology ENNReal
noncomputable section
namespace Crossing.Contact.NearbyGraph
open Crossing.Contact.Alignment
variable {n : ℕ} {K : Set (Model.X n)} {v c L : ℝ} {g : Model.X n → ℝ}

/-- Uniform transfer near any limiting body. A single good shift may be
suboptimal in displacement. The mass square is not assumed at that shift. -/
theorem uniform_alignment (hn : 1 ≤ n) (hk : Model.body K) (hv : 0 < v)
    (hc : 0 < c) (M : ℝ) (hL : 0 ≤ L) :
    ∃ ρ C : ℝ, 0 < ρ ∧ 0 < C ∧ ∀ {η : ℝ} (_ : η ≤ ρ)
      (h : NearbyGraph K v c M η) (μ : Measure (Model.X n)),
      μ univ = Model.perimeter h.E →
      (∃ t, h.trunc t + boundary h.S μ t + layer h.S h.E t ≤ L * h.loss) →
      ∀ u, (∀ z, h.trunc u ≤ h.trunc z) →
        total h.S h.E h.forward μ u ≤ C * h.loss := by
  obtain ⟨p,a,ha,hi⟩ := signed_inner_ball hn hk
  let r := min a 1
  have hr : 0 < r := lt_min ha zero_lt_one
  have hr' : r ≤ 1 := min_le_right _ _
  have hr₀ : r ≤ a := min_le_left _ _
  have hM : 0 ≤ perimeterFactor r M c := abs_nonneg _
  have hf : 0 ≤ full n v r L := by unfold full; positivity
  refine ⟨r,_,hr,transfer_pos n hv hr hM hf,?_⟩
  intro η hη h μ hμ hgood u hu
  have hb : closedBall p r ⊆ h.S := fun _ hy => h.lower
    (le_trans (hi (closedBall_subset_closedBall hr₀ hy)) (neg_le_neg (hη.trans hr₀)))
  let _ : IsFiniteMeasure μ := ⟨hμ.trans_lt h.target.2.1.2⟩
  have hP : μ.real univ ≤ h.loss + perimeterFactor r M c * (v + h.loss) := by
    rw [measureReal_def,hμ]
    exact h.exactGraph.perimeter_bound hn hv.le hc (hη.trans hr') hr hb
  have hS : volume.real h.S = v := by
    rw [measureReal_def,h.mass,ENNReal.toReal_ofReal hv.le]
  exact all_minimizers hn h.stationary.1 hv hS hr hr' hb h.target.2.1.1
    (h.target.2.2.trans h.mass.symm) h.measurable h.loss_bounds.1 hM hP hgood u hu

/-- If the two layer integrals are controlled at even one minimizing
shift, the regularized 10.1 estimate supplies the displacement there.
The four terms then hold at every minimizer on this same graph. -/
theorem uniform_alignment_of_one_minimum (hn : 1 ≤ n) (hv : 0 < v)
    (hg : Model.potential g) (hm : Model.convexMin g v K) (hc : 0 < c)
    (M : ℝ) (hL : 0 ≤ L) :
    ∃ ρ C : ℝ, 0 < ρ ∧ 0 < C ∧ ∀ {η : ℝ} (_ : η ≤ ρ)
      (h : NearbyGraph K v c M η) (μ : Measure (Model.X n)),
      μ univ = Model.perimeter h.E →
      (∃ t, (∀ z, h.trunc t ≤ h.trunc z) ∧
        boundary h.S μ t + layer h.S h.E t ≤ L * h.loss) →
      ∀ u, (∀ z, h.trunc u ≤ h.trunc z) →
        total h.S h.E h.forward μ u ≤ C * h.loss := by
  obtain ⟨r,D,hr,hD,htr⟩ := uniform_trace hn hv hg hm hc M
  obtain ⟨s,C,hs,hC,ht⟩ := uniform_alignment hn hm.1 hv hc M (add_nonneg hD.le hL)
  refine ⟨min r s,C,lt_min hr hs,hC,?_⟩
  intro η hη h μ hμ hgood
  obtain ⟨t,hmin,hB⟩ := hgood
  apply ht (hη.trans (min_le_right _ _)) h μ hμ
  have hA : h.trunc t ≤ D * h.loss :=
    htr (h.enlarge (hη.trans (min_le_left _ _))) t hmin
  exact ⟨t,by linarith only [hA,hB]⟩

end Crossing.Contact.NearbyGraph
