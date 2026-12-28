import Frontier.TailExponent
import Frontier.CenterInfimum
import Frontier.ProfileTransfer
import Frontier.UniformSupport

/-! One estimate for every translating vector and every first-moment
competitor. No choice of a minimum, no second moment bound. -/
open Set MeasureTheory MeasureTheory.Measure
open scoped ENNReal
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K : Set (Model.X n)} {g : Model.X n → ℝ} {m v : ℝ}

theorem uniform_centered_offsets (hn : 2 ≤ n) (hv : 0 < v)
    (hu : Model.uniform g m) (hm : Model.convexMin g v K)
    (hc : Model.center K = 0) :
    ∃ A : ℝ, 0 < A ∧ ∀ E, Model.adm v E → IntegrableOn id E volume →
      ∀ t : Model.X n, Model.centeredCost K E ≤ ENNReal.ofReal
        (A * (Model.gap g K E + volume.real (symmDiff E ((fun x => x+t) '' K)))) := by
  have h1 : 1 ≤ n := by omega
  have hg := uniform_potential hu
  have hp := (smooth_gradient_C1 (hu.2.1.of_le (by simp))).continuous
  have hb (u : Model.X n) := (translate_balance_of_bounded_comparison hg.1 hm.1 u
    (fun _ => convex_min_bounded_comparison h1 hv hg hm)).1
  obtain ⟨a,ha,hspread⟩ := uniform_direction_spread hm.1 hu
  obtain ⟨A,hA,hper⟩ := convex_min_perimeter_l1 h1 hv hg hm
  obtain ⟨L,hL,hl⟩ := convex_gradient_bounded_on_compact hg.1 hm.1.1
  obtain ⟨R,hr⟩ := hm.1.1.isBounded.exists_norm_le
  obtain ⟨z,hz⟩ := hm.1.2.2
  have hR : 0 ≤ R := (norm_nonneg z).trans (hr z (interior_subset hz))
  have hvk : volume.real K = v := by
    rw [measureReal_def,hm.2.1,ENNReal.toReal_ofReal hv.le]
  refine ⟨(8*v*(1+A) + 16*(L*R)*v)/a + 2*R,by positivity,?_⟩
  intro E he hi t
  let S := (fun x => x+t) '' K
  have hvol : volume E = volume K := he.2.2.trans hm.2.1.symm
  have hfin : volume (symmDiff E S) ≠ ⊤ := by
    have hf : volume (E ∪ S) ≠ ⊤ := ne_top_of_le_ne_top
      (ENNReal.add_ne_top.mpr ⟨hvol.trans_ne hm.1.1.measure_ne_top,
        (hm.1.1.image (continuous_id.add_const t)).measure_ne_top⟩) (measure_union_le _ _)
    apply ne_top_of_le_ne_top hf
    apply measure_mono
    rintro x (h|h)
    · exact Or.inl h.1
    · exact Or.inr h.1
  have hs : volume.real (E \ S) ≤ volume.real (symmDiff E S) :=
    measureReal_mono (fun _ h => Or.inl h) hfin
  have hG := gap_nonneg_first_moment hn hv hg hm he hi
  have hM := add_nonneg hG (mul_nonneg hA.le
    (show 0 ≤ volume.real (symmDiff E S) from measureReal_nonneg))
  have hgap : Model.correlation g K E - Model.correlation g K K ≤
      Model.gap g K E + A * volume.real (symmDiff E S) := by
    unfold Model.gap S
    linarith only [hper E he t]
  have ht := correlation_controls_tail hm.1 hg.1 hp hb hspread he.2.1.1 hi hv hvk
    hvol t hl hr hL hR hM hgap
  exact (centeredCost_le_exterior hm.1 hc he.2.1.1 hvol hi hr t).trans
    (ENNReal.ofReal_le_ofReal (exterior_offset_bound hv ha hA hL hR
      measureReal_nonneg hs hG ht))

end Crossing.Contact
end
