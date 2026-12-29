module

public import Frontier.InnerComparison
public import Frontier.RollingNormal

@[expose] public section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal Pointwise
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K E F : Set (Model.X n)} {g : Model.X n → ℝ} {a v w r R m : ℝ}

/-- A gain transferred to every test on E bounds the difference of the
two variational perimeters, even if P(E) has not yet been shown finite. -/
theorem transferred_test_gain {z : ℝ} (hK : Model.perimeter K < ⊤)
    (ht : ∀ Y, Model.test Y univ → ∃ W, Model.test W univ ∧
      (∫ x in E, Model.divField Y x) + z ≤ ∫ x in K, Model.divField W x) :
    Model.perimeter E < ⊤ ∧
      (Model.perimeter E).toReal + z ≤ (Model.perimeter K).toReal := by
  have hb (Y) (hY : Model.test Y univ) :
      (∫ x in E, Model.divField Y x) ≤ (Model.perimeter K).toReal - z := by
    obtain ⟨W,hW,hw⟩ := ht Y hY
    apply le_sub_iff_add_le.mpr
    refine hw.trans ((ENNReal.ofReal_le_iff_le_toReal hK.ne).mp ?_)
    exact le_iSup_of_le W (le_iSup_of_le hW le_rfl)
  have h0 : Model.test (fun _ : Model.X n => (0 : Model.X n)) univ :=
    ⟨contDiff_const, by simp [HasCompactSupport, tsupport, Function.support], subset_univ _,fun _ => by simp⟩
  have hpos : 0 ≤ (Model.perimeter K).toReal - z := by
    simpa [Model.divField] using hb _ h0
  have hs : Model.perimeter E ≤ ENNReal.ofReal ((Model.perimeter K).toReal - z) := by
    unfold Model.perimeter Model.perimeterIn
    exact iSup_le fun Y => iSup_le fun hY => ENNReal.ofReal_le_ofReal (hb Y hY)
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hs
  rw [ENNReal.toReal_ofReal hpos] at h
  exact ⟨hs.trans_lt ENNReal.ofReal_lt_top,le_sub_iff_add_le.mp h⟩

theorem transfer_inner_compare {C L : ℝ} (hK : Model.perimeter K < ⊤)
    (hC : 0 ≤ C) (ha : 0 < volume.real (K \ E)) (ha' : volume (K \ E) ≠ ⊤)
    (hinner : Model.perimeter K ≤ Model.perimeter E + ENNReal.ofReal C * volume (K \ E))
    (ht : ∀ Y, Model.test Y univ → ∃ W, Model.test W univ ∧
      (∫ x in E, Model.divField Y x) + volume.real (K \ E) * L ≤
        ∫ x in K, Model.divField W x) :
    L ≤ C := by
  obtain ⟨hp,hl⟩ := transferred_test_gain hK ht
  have hf := (ENNReal.add_lt_top.mpr ⟨hp,ENNReal.mul_lt_top
    (ENNReal.ofReal_lt_top (r := C)) (lt_top_iff_ne_top.mpr ha')⟩).ne
  have h := ENNReal.toReal_mono hf hinner
  rw [ENNReal.toReal_add hp.ne (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ha'),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal hC] at h
  apply le_of_mul_le_mul_left _ ha
  unfold Measure.real at *
  linarith only [hl,h]

end Crossing.Contact
end
