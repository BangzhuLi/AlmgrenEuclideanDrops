module

public import Frontier.PerimeterTest
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.MeasureTheory.Measure.Regular

@[expose] public section

/-! Compact smooth approximation of indicators with one open error set. -/
open Set Filter Metric MeasureTheory MeasureTheory.Measure LiMath.Analysis
open scoped Topology ENNReal ContDiff
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {A : Set (Model.X n)}

theorem indicator_smooth_sandwich (ha : MeasurableSet A) (hf : volume A ≠ ⊤)
    {ε : ℝ} (he : 0 < ε) :
    ∃ (K U : Set (Model.X n)) (φ : Model.X n → ℝ), IsCompact K ∧ K ⊆ A ∧
      A ⊆ U ∧ IsOpen U ∧ volume U ≠ ⊤ ∧
      volume.real A < volume.real K + ε ∧ volume.real (U \ A) < ε ∧
      ContDiff ℝ 1 φ ∧ HasCompactSupport φ ∧
      (∀ x, φ x ∈ Icc 0 1) ∧ (∀ x ∈ K, φ x = 1) ∧ (∀ x ∉ U, φ x = 0) := by
  have he' := (ENNReal.ofReal_pos.mpr he).ne'
  obtain ⟨K,hKA,hK,hKε⟩ := ha.exists_isCompact_lt_add hf he'
  obtain ⟨U,hAU,hU,hUf,hUε⟩ := ha.exists_isOpen_sdiff_lt hf he'
  obtain ⟨r,_,hr⟩ := hK.isBounded.subset_ball_lt 0 0
  obtain ⟨φ,hφ,hb,hs,ht⟩ := exists_contDiff_support_eq_eq_one_iff (n := 1)
    (hU.inter (isOpen_ball (x := (0 : Model.X n)) (ε := r))) hK.isClosed
    (subset_inter (hKA.trans hAU) hr)
  have hc : HasCompactSupport φ := by
    change IsCompact (closure (Function.support φ))
    rw [hs]
    exact (isBounded_ball.subset inter_subset_right).isCompact_closure
  refine ⟨K,U,φ,hK,hKA,hAU,hU,hUf.ne,?_,?_,hφ,hc,
    fun x => hb ⟨x,rfl⟩,fun x hx => (ht x).mp hx,fun x hx => ?_⟩
  · have h := (ENNReal.toReal_lt_toReal hf
      (ENNReal.add_ne_top.mpr ⟨hK.measure_ne_top, ENNReal.ofReal_ne_top⟩)).mpr hKε
    rwa [ENNReal.toReal_add hK.measure_ne_top ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal he.le] at h
  · have h := (ENNReal.toReal_lt_toReal (hUε.trans ENNReal.ofReal_lt_top).ne
      ENNReal.ofReal_ne_top).mpr hUε
    rwa [ENNReal.toReal_ofReal he.le] at h
  · by_contra h
    have hx' : x ∈ Function.support φ := h
    rw [hs] at hx'
    exact hx hx'.1

end Crossing.Contact
end
