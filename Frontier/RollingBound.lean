import Frontier.BodyPerimeter
import Frontier.ConvexRolling

/-! Quantitative inner comparison uniform over every admissible
convex-class minimizer contained in the prescribed ball. -/
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff NNReal ENNReal Pointwise
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K E : Set (Model.X n)} {g : Model.X n → ℝ}
  {v r R B C b : ℝ} {p u o : Model.X n}

/-- One comparison body for the geometric data v,R is enough. If
no such body exists the bound is vacuous. The potentials can vary. -/
theorem common_perimeter_of_convex_min (hv : 0 < v) (hR : 0 ≤ R) (hb : 0 ≤ B) (n : ℕ) :
    ∃ P : ℝ, 0 ≤ P ∧ ∀ (g : Model.X n → ℝ) (K : Set (Model.X n)),
      Model.potential g → Model.convexMin g v K → K ⊆ closedBall 0 R →
      (∀ x ∈ closedBall 0 (3 * R), ‖g x‖ ≤ B) → (Model.perimeter K).toReal ≤ P := by
  by_cases h : ∃ E : Set (Model.X n), Model.body E ∧ volume E = ENNReal.ofReal v ∧
      E ⊆ closedBall 0 R
  · obtain ⟨E,hE,hvE,hsE⟩ := h
    refine ⟨(Model.perimeter E).toReal + 2*B*v,by positivity,?_⟩
    intro g K hg hm hs hB
    have hmono : closedBall (0 : Model.X n) R ⊆ closedBall 0 (3 * R) :=
      closedBall_subset_closedBall (by linarith only [hR])
    have hbound (A : Set (Model.X n)) (hA : Model.body A) (hsA : A ⊆ closedBall 0 R)
        (hvA : volume A = ENNReal.ofReal v) : |∫ x in A, g x| ≤ B*v := by
      have ht := norm_setIntegral_le_of_norm_le_const (μ := volume) (f := g)
        (s := A) hA.1.measure_lt_top (fun x hx => hB x (hmono (hsA hx)))
      rwa [Real.norm_eq_abs,Measure.real,hvA,ENNReal.toReal_ofReal hv.le] at ht
    have he := hm.2.2 E hE hvE
    have hreal (A : Set (Model.X n)) (hA : Model.body A) := energy_eq_real_bounded
      (show Model.finitePerimeter A from ⟨hA.1.measurableSet,body_perimeter_lt_top hA⟩)
      hA.1.isBounded hg
    rw [hreal K hm.1,hreal E hE,EReal.coe_le_coe_iff] at he
    linarith only [he,(abs_le.mp (hbound K hm.1 hs hm.2.1)).1,
      (abs_le.mp (hbound E hE hsE hvE)).2]
  exact ⟨0,le_rfl,fun _ K _ hm hs _ => (h ⟨K,hm.1,hm.2.1,hs⟩).elim⟩

theorem common_inner_of_convex_min (hn : 1 ≤ n) (hv : 0 < v) (hR : 0 ≤ R) (hb : 0 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (g : Model.X n → ℝ) (K : Set (Model.X n)),
      Model.potential g → Model.convexMin g v K → K ⊆ closedBall 0 R →
      (∀ x ∈ closedBall 0 (3 * R), ‖g x‖ ≤ B) → ∀ E ⊆ K, Convex ℝ E →
      Model.perimeter K ≤ Model.perimeter E + ENNReal.ofReal C * volume (K \ E) := by
  obtain ⟨P,hP,hbound⟩ := common_perimeter_of_convex_min hv hR hb n
  refine ⟨2 * P / v + 2 * B,by positivity,?_⟩
  intro g K hg hm hs hB E hEK he
  have hle := hbound g K hg hm hs hB
  have hf : volume E ≠ ⊤ := ((measure_mono hEK).trans_lt hm.1.1.measure_lt_top).ne
  have hd : volume (K \ E) = ENNReal.ofReal (v - volume.real E) := by
    rw [measure_sdiff hEK (he.nullMeasurableSet volume) hf, hm.2.1, Measure.real,
      ENNReal.ofReal_sub _ ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hf]
  have hc : 0 ≤ 2 * (Model.perimeter K).toReal / v + 2 * B := by positivity
  have hu := convex_min_inner_bound hn hv hg hm hR hs hb hB he hEK
  rw [ENNReal.ofReal_mul hc,← hd] at hu
  refine hu.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_)
    bot_le))
  gcongr

end Crossing.Contact
end
