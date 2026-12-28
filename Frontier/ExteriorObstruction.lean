import Frontier.AsymTransfer
import Frontier.BudgetSequence
import Frontier.GapIdentity
import Frontier.ExteriorLayer

/-! A violation of a fixed square estimate persists in a transport graph
with bounded target and source in any prescribed collar. -/
open Set Filter MeasureTheory Metric LiMath.Analysis
open scoped Topology ENNReal
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K E : Set (Model.X n)} {g : Model.X n → ℝ} {v c τ : ℝ}

theorem fixed_source_defect_of_gap_lt (hn : 2 ≤ n) (hv : 0 < v) (hg : Model.potential g)
    (hm : Model.convexMin g v K) (he : Model.adm v E) (hfin : Model.energy g E < ⊤)
    (hgap : Model.gap g K E < c * (Model.asymmetry K E)^2) (hτ : 0 < τ) :
    ∃ (S F : Set (Model.X n)) (d η : ℝ),
      Model.body S ∧ volume S = volume K ∧ 0 < η ∧ η < τ ∧
      {z | signedSupport K z ≤ -η} ⊆ S ∧ S ⊆ {z | signedSupport K z ≤ η} ∧
      Bornology.IsBounded F ∧ Model.adm v F ∧ DefectRealized S F d ∧
      0 ≤ d ∧ d + η < c * (Model.asymmetry K F)^2 := by
  have hK := (convex_min_global hn hv hg hm).1.2.1
  have hbud := (energy_gap_identity hg hm.1.1 hK he.2.1 (he.2.2.trans hm.2.1.symm) hfin).ge
  obtain ⟨η,R,P,S,f,hη,_,hp,hj,_,ht⟩ :=
    budget_defect_sequence hn hv hg hm he hfin hbud hτ 0
  let F := fun j => (E ∩ closedBall 0 (R j)) ∪ P j
  have hf (j : ℕ) : volume (F j) ≠ ⊤ := ((hp j).adm he).2.2.trans_ne ENNReal.ofReal_ne_top
  have hlim := asymmetry_tendsto (S := fun _ => K) hm.1.1 (fun _ => hm.1.1)
    (he.2.2.trans_ne ENNReal.ofReal_ne_top) hf ht (by simp)
  have hl : Tendsto (fun j => Model.gap g K E + 4 * η j) atTop (𝓝 (Model.gap g K E)) := by
    simpa only [mul_zero,add_zero] using (hη.const_mul 4).const_add (Model.gap g K E)
  have hr := (hlim.pow 2).const_mul c
  obtain ⟨b,hb,hb'⟩ := exists_between hgap
  obtain ⟨j,hlj,hrj⟩ := ((hl.eventually (gt_mem_nhds hb)).and
    (hr.eventually (lt_mem_nhds hb'))).exists
  obtain ⟨hj0,hηj,_,hS,hvol,hlo,hhi,hd,hsmall⟩ := hj j
  refine ⟨S j,F j,f j,η j,hS,hvol,hj0,hηj,hlo,hhi,(hp j).bound,(hp j).adm he,hd,
    realized_nonneg hd,?_⟩
  exact (show f j + η j < b by linarith only [hlj,hsmall]).trans hrj

theorem exterior_obstruction (hn : 2 ≤ n) (hv : 0 < v) (hg : Model.potential g)
    (hm : Model.convexMin g v K) {p : Model.X n} {r : ℝ}
    (hr : 0 < r) (hr1 : r ≤ 1) (hb : closedBall p r ⊆ K)
    (hfail : ¬ ∃ c : ℝ, 0 < c ∧ ∀ E, Model.adm v E →
      Model.energy g K + (Model.bregman g K E : EReal) +
        ((c * (Model.asymmetry K E)^2 : ℝ) : EReal) ≤ Model.energy g E)
    (hτ : 0 < τ) {C : ℝ} (hC : 0 < C) :
    ∃ (S F : Set (Model.X n)) (d η : ℝ),
      Model.body S ∧ volume S = volume K ∧ 0 < η ∧ η < τ ∧
      {z | signedSupport K z ≤ -η} ⊆ S ∧ S ⊆ {z | signedSupport K z ≤ η} ∧
      Bornology.IsBounded F ∧ Model.adm v F ∧ DefectRealized S F d ∧
      0 ≤ d ∧ ∀ u, C * (d + η) < ∫ y in F, outerHeight K u y := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hvK : volume.real K = v := by rw [Measure.real,hm.2.1,ENNReal.toReal_ofReal hv.le]
  let B : ℝ := 24 * n * v
  have hB : 0 < B := by unfold B; positivity
  let c := r/(B*C)
  have hc : 0 < c := div_pos hr (mul_pos hB hC)
  push Not at hfail
  obtain ⟨E,he,hbad⟩ := hfail c hc
  have hfin : Model.energy g E < ⊤ := hbad.trans_le le_top
  have hK := (convex_min_global hn hv hg hm).1.2.1
  have hgap := lt_of_not_ge (mt (energy_asymmetry_iff_gap hg hm.1.1 hK he.2.1
    (he.2.2.trans hm.2.1.symm) hfin).mpr hbad.not_ge)
  obtain ⟨S,F,d,η,hS,hvol,h0,hη,hlo,hhi,hbF,hF,hd,hd0,hsmall⟩ :=
    fixed_source_defect_of_gap_lt hn hv hg hm he hfin hgap hτ
  refine ⟨S,F,d,η,hS,hvol,h0,hη,hlo,hhi,hbF,hF,hd,hd0,fun u => ?_⟩
  have h := asymmetry_sq_le_outerHeight (by omega : 1 ≤ n) hm.1 hr hr1 hb
    hF.2.1.1 (hF.2.2.trans hm.2.1.symm) u
  rw [hvK] at h
  apply (mul_lt_mul_iff_right₀ hB).mp
  refine lt_of_lt_of_le ?_ h
  rw [← mul_assoc]
  unfold c at hsmall
  rw [div_mul_eq_mul_div] at hsmall
  rw [mul_comm (B*C)]
  exact (lt_div_iff₀ (mul_pos hB hC)).mp hsmall

end Crossing.Contact
end
