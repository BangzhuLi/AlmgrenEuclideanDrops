module

public import Frontier.MomentGap

@[expose] public section
/-! First-moment exhaustion, retaining the true transport loss. -/
open Set Filter MeasureTheory Metric LiMath.Analysis
open MeasureTheory.Measure
open scoped Topology ContDiff NNReal ENNReal Pointwise
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K : Set (Model.X n)} {p u x : Model.X n} {r t b : ℝ}
variable {g : Model.X n → ℝ} {v a : ℝ}

variable {E A D : Set (Model.X n)} {y : Model.X n} {ε d B τ : ℝ}
open Crossing.Jacobian Crossing.Alex

/-- Keep the genuine transport pair on every step of the approximation,
with an arbitrarily prescribed minimum radius for the retained core. -/
theorem moment_defect_sequence (hn : 2 ≤ n) (hv : 0 < v) (hg : Model.potential g)
    (hm : Model.convexMin g v K) (he : Model.adm v E) (hi : IntegrableOn id E)
    (hτ : 0 < τ) (T : ℝ) :
    ∃ (η R : ℕ → ℝ) (P S : ℕ → Set (Model.X n)) (f : ℕ → ℝ),
      Tendsto η atTop (𝓝 0) ∧ Tendsto R atTop atTop ∧
      (∀ j, Replacement (fun x => ‖x‖) E (E ∩ closedBall 0 (R j)) (E \ closedBall 0 (R j)) (P j) (η j)) ∧
      (∀ j, 0 < η j ∧ η j < τ ∧ T < R j ∧ Model.body (S j) ∧ volume (S j) = volume K ∧
        {z | signedSupport K z ≤ -η j} ⊆ S j ∧ S j ⊆ {z | signedSupport K z ≤ η j} ∧
        DefectRealized (S j) ((E ∩ closedBall 0 (R j)) ∪ P j) (f j) ∧ f j < Model.gap g K E + 3*η j) ∧
      (∀ᵐ x ∂volume, ∀ᶠ j in atTop, x ∈ S j ↔ x ∈ K) ∧
      Tendsto (fun j => volume (symmDiff ((E ∩ closedBall 0 (R j)) ∪ P j) E)) atTop (𝓝 0) := by
  obtain ⟨η,_,_,_,hη,_,_,hη0,_⟩ := exists_seq_strictAnti_strictMono_tendsto hτ
  choose R hR P hp hcost using fun j =>
    exists_moment_replacement hn hg.1 hm.1.1 he (he.2.2.trans hm.2.1.symm) hi
      (hη j).1 (max T (j:ℝ))
  let F := fun j => (E ∩ closedBall (0 : Model.X n) (R j)) ∪ P j
  have hiF (j) : IntegrableOn id (F j) :=
    (continuous_id.continuousOn.integrableOn_compact
      (hp j).bound.isCompact_closure).mono_set subset_closure
  have hvol (j) : volume (F j) = volume K := ((hp j).adm he).2.2.trans hm.2.1.symm
  choose S f hb hv' hlo hhi hd hf using fun j =>
    exists_small_defect (by omega : 1 ≤ n) hv hg hm (hp j).bound (hp j).finite
      (hvol j) (hη j).1 (c := Model.gap g K (F j))
      (b := Model.gap g K E + 3*η j)
      (by exact (hcost j).trans (by linarith only [(hη j).1]))
      ((gap_le_iff_forall_couplings hg.1 hm.1.1 (hp j).finite.1 (hvol j) (hiF j)).mp le_rfl)
  have hRt : Tendsto R atTop atTop := tendsto_atTop_mono
    (fun j => (max_lt_iff.mp (hR j)).2.le) tendsto_natCast_atTop_atTop
  refine ⟨η,R,P,S,f,hη0,hRt,hp,fun j => ⟨(hη j).1,(hη j).2,(max_lt_iff.mp (hR j)).1,
    hb j,hv' j,hlo j,hhi j,hd j,hf j⟩,
    signed_sandwich_ae (by omega : 1 ≤ n) hm.1 hη0 hlo hhi,?_⟩
  have ht := (outside_volume_tendsto he.2.1.1 (he.2.2.trans_ne ENNReal.ofReal_ne_top) 0).comp hRt
  have hh := ht.add ht
  rw [zero_add] at hh
  exact hh.congr' (Eventually.of_forall fun j => (replacement_symmDiff (hp j)).symm)


end Crossing.Contact
end
