module

public import Frontier.MomentSequence
public import Frontier.ProfileTransfer
public import Frontier.GeneralDrops
public import Frontier.FlatTranslations

@[expose] public section

/-! Quantitative local perimeter control from the true gap, with only a first
moment on the target. In particular zero gap forces finite energy. -/
open Set Filter MeasureTheory Metric LiMath.Analysis
open MeasureTheory.Measure
open scoped Topology ContDiff NNReal ENNReal Pointwise
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K : Set (Model.X n)} {p u x : Model.X n} {r t b : ℝ}
variable {g : Model.X n → ℝ} {v a : ℝ}

variable {E A D : Set (Model.X n)} {y : Model.X n} {ε d B τ : ℝ}
open Crossing.Jacobian Crossing.Alex

theorem gap_interior_test (hn : 2 ≤ n) (hv : 0 < v) (hg : Model.potential g)
    (hm : Model.convexMin g v K) (he : Model.adm v E) (hiE : IntegrableOn id E)
    (hy : y ∈ interior (convexHull ℝ (volume.restrict E).support)) :
    ∃ r c : ℝ, 0 < r ∧ 0 < c ∧ ∀ Z, Model.test Z (ball y r) → c * (∫ z in E, traceDiv Z z) ≤ Model.gap g K E := by
  obtain ⟨s,r,T,c,hs,hr,hc,hcF⟩ := uniform_local_loss hn he.2.1.1 hm.1 hy
  obtain ⟨η,R,P,S,f,hη,hR,hp,hd,_,_⟩ := moment_defect_sequence hn hv hg hm he hiE hs T
  refine ⟨r,c,hr,hc,?_⟩
  intro Z hz
  have hi : Integrable (traceDiv Z) := by
    have h := integrable_divField_test hz
    simpa only [show Model.divField Z = traceDiv Z from funext (divField_eq_traceDiv Z)] using h
  have hlim := (replacement_integral_tendsto he.2.1.1 (he.2.2.trans_ne ENNReal.ofReal_ne_top)
    hR hp hi).const_mul c
  have ht : Tendsto (fun j => Model.gap g K E + 3 * η j) atTop (𝓝 (Model.gap g K E)) := by
    simpa only [mul_zero,add_zero] using (hη.const_mul 3).const_add (Model.gap g K E)
  refine le_of_tendsto_of_tendsto hlim ht (Eventually.of_forall fun j => ?_)
  obtain ⟨_,hsj,hTj,hSj,_,hlo,hhi,hF,hf⟩ := hd j
  refine (hcF (S j) _ (f j) hSj (fun z h => hlo (le_trans h (neg_le_neg hsj.le)))
    (fun z h => le_trans (hhi h) hsj.le) ?_ (hp j).bound (hp j).finite hF Z hz).trans hf.le
  exact fun z h => Or.inl ⟨h.1,closedBall_subset_closedBall hTj.le h.2⟩

theorem gap_interior_perimeter (hn : 2 ≤ n) (hv : 0 < v) (hg : Model.potential g)
    (hm : Model.convexMin g v K) (he : Model.adm v E) (hiE : IntegrableOn id E)
    (hy : y ∈ interior (convexHull ℝ (volume.restrict E).support)) :
    ∃ r c : ℝ, 0 < r ∧ 0 < c ∧
      Model.perimeterIn E (ball y r) ≤ ENNReal.ofReal (Model.gap g K E / c) := by
  obtain ⟨r,c,hr,hc,ht⟩ := gap_interior_test hn hv hg hm he hiE hy
  refine ⟨r,c,hr,hc,iSup_le fun Z => iSup_le fun hz => ?_⟩
  simp only [divField_eq_traceDiv]
  exact ENNReal.ofReal_le_ofReal ((le_div_iff₀' hc).mpr (ht Z hz))

theorem finite_energy_of_zero_gap (hn : 2 ≤ n) (hv : 0 < v) (hg : Model.potential g)
    (hm : Model.convexMin g v K) (he : Model.adm v E) (hiE : IntegrableOn id E)
    (hz : Model.gap g K E = 0) : Model.energy g E < ⊤ := by
  have hp : 0 < volume E := he.2.2.symm ▸ ENNReal.ofReal_pos.mpr hv
  obtain ⟨hb,ha⟩ := body_of_local_zero_test he.2.1.1 hp
    (he.2.2.trans_ne ENNReal.ofReal_ne_top) (by
      intro y hy
      obtain ⟨r,c,hr,hc,h⟩ := gap_interior_test hn hv hg hm he hiE hy
      exact ⟨r,hr,fun Z hZ => nonpos_of_mul_nonpos_right ((h Z hZ).trans_eq hz) hc⟩)
  rw [energy_congr_ae g ha,energy_eq_real_bounded
    ⟨hb.1.measurableSet,body_perimeter_lt_top hb⟩ hb.1.isBounded hg]
  exact EReal.coe_lt_top _

theorem gap_zero_iff_translate (hn : 2 ≤ n) (hv : 0 < v) (hg : Model.potential g)
    (hm : Model.convexMin g v K) (he : Model.adm v E) (hiE : IntegrableOn id E) :
    Model.gap g K E = 0 ↔ Model.translate K E := by
  have hf : Model.gap g K E = 0 ∨ Model.translate K E → Model.energy g E < ⊤ := by
    rintro (hz | ⟨a,ha⟩)
    · exact finite_energy_of_zero_gap hn hv hg hm he hiE hz
    · rw [energy_congr_ae g ha,body_translate_energy hg hm.1]
      exact EReal.coe_lt_top _
  have aux (h : Model.energy g E < ⊤) :
      Model.gap g K E = 0 ↔ Model.translate K E := by
    have hK := (convex_min_global hn hv hg hm).1.2.1
    rw [← convex_min_equality_iff_translate hn hv hg hm he h]
    have hvol := he.2.2.trans hm.2.1.symm
    have hi := (energy_lt_top_iff_integrableOn he.2.1 (hvol.trans_ne hm.1.1.measure_ne_top) hg).mp h
    have hb := (bregman_remainder_eq_gap hg hm.1.1 he.2.1.1 hvol hi).1
    rw [← energy_gap_identity hg hm.1.1 hK he.2.1 hvol h,
      energy_eq_real_bounded hK hm.1.1.isBounded hg, ← EReal.coe_ennreal_toReal hb,
      ← EReal.coe_add, ← EReal.coe_add, EReal.coe_eq_coe_iff]
    exact ⟨fun h0 => by rw [h0,add_zero], fun heq => by linarith only [heq]⟩
  exact ⟨fun h => (aux (hf (.inl h))).mp h, fun h => (aux (hf (.inr h))).mpr h⟩

end Crossing.Contact
end
