module

public import Frontier.StrictInterior

@[expose] public section

/-! A single compact target for the rigidity step. -/
open Set Filter MeasureTheory Metric LiMath.Analysis
open MeasureTheory.Measure
open scoped Topology ContDiff NNReal ENNReal Pointwise
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K : Set (Model.X n)} {p u x : Model.X n} {r t b : ℝ}
variable {g : Model.X n → ℝ} {v a : ℝ}

variable {E A D : Set (Model.X n)} {y : Model.X n} {ε d B τ : ℝ}
open Crossing.Jacobian Crossing.Alex

theorem realized_nonneg {d : ℝ} (h : DefectRealized K E d) : 0 ≤ d := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hf,hd⟩ := h
  exact (add_nonneg hf.inverse_nonneg (integral_nonneg_of_ae hf.nonneg)).trans_eq hd

/-- For a fixed bounded target there is no moving-domain error on the inverse side.
The same slopes and potentials give both deficits. Their sum tends to zero. -/
theorem fixed_target_defects (hn : 2 ≤ n) (hv : 0 < v) (hg : Model.potential g)
    (hm : Model.convexMin g v K) (he : Model.adm v E) (hb : Bornology.IsBounded E)
    (heq : Model.energy g K + (Model.bregman g K E : EReal) = Model.energy g E) :
    ∃ (S : ℕ → Set (Model.X n)) (f : ℕ → ℝ) (p : Model.X n) (s R : ℝ),
      0 < s ∧ 0 < R ∧ Tendsto f atTop (𝓝 0) ∧
      (∀ j, Model.body (S j) ∧ volume (S j) = volume K ∧ closedBall p s ⊆ S j ∧
        S j ⊆ closedBall 0 R ∧ DefectRealized (S j) E (f j)) ∧
      (∀ᵐ x ∂volume, ∀ᶠ j in atTop, x ∈ S j ↔ x ∈ K) := by
  have hn' : 1 ≤ n := by omega
  obtain ⟨p,s,hs,hball⟩ := signed_inner_ball hn' hm.1
  obtain ⟨R,hR⟩ := (signed_sublevel_compact hn' hm.1 s).exists_bound_of_continuousOn
    (continuous_id (X := Model.X n)).continuousOn
  obtain ⟨η,_,_,_,hη,_,_,hη0,_⟩ := exists_seq_strictAnti_strictMono_tendsto hs
  have hf := (convex_min_global hn hv hg hm).1.2.1
  have h0 : Model.energy g E ≤ Model.energy g K + (Model.bregman g K E : EReal) +
      ((0:ℝ) : EReal) := by simp only [heq,EReal.coe_zero,add_zero,le_refl]
  choose S f hS hvol hlo hhi hd heps using fun j =>
    exists_small_defect hn' hv hg hm hb he.2.1 (he.2.2.trans hm.2.1.symm) (hη j).1
      (hη j).1 (fun _ hπ => all_plans_upper hm.1.1 hf hb he.2.1 hg h0 hπ)
  have hl : Tendsto f atTop (𝓝 0) := tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds hη0 (fun j => realized_nonneg (hd j)) (fun j => (heps j).le)
  refine ⟨S,f,p,s,|R|+1,hs,by positivity,hl,fun j => ⟨hS j,hvol j,?_,?_,hd j⟩,
    signed_sandwich_ae hn' hm.1 hη0 hlo hhi⟩
  · exact fun z hz => hlo j (le_trans (hball hz) (neg_le_neg (hη j).2.le))
  · intro z hz
    rw [mem_closedBall,dist_zero_right]
    exact le_trans (hR z (le_trans (hhi j hz) (hη j).2.le))
      ((le_abs_self R).trans (le_add_of_nonneg_right zero_le_one))


end Crossing.Contact
end
