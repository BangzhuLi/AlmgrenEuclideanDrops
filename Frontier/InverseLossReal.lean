import Frontier.InverseCostBonus

/-! Convert a finite extended-real budget back to a genuine deficit.
No infinite mass disappears through the use of toReal. -/
open Set Filter MeasureTheory Metric
open scoped NNReal ENNReal Topology
noncomputable section
namespace Crossing.Contact
open Crossing.Alex Crossing.Jacobian
variable {n : ℕ} {E Ω V U : Set (Model.X n)} {ψ : Model.X n → ℝ}
  {H : Model.X n → Model.X n →L[ℝ] Model.X n} {B : ℝ}
  {m : Measure (Model.X n)}

theorem weighted_loss_real {a b : ℝ} {P A C D F : ℝ≥0∞}
    (ha : 0 < a) (hb : 0 < b) (hp : P < ⊤)
    (h : A + ENNReal.ofReal a * (C + (1/2 : ℝ≥0∞) * D) + ENNReal.ofReal b * F ≤ P) :
    A < ⊤ ∧ C < ⊤ ∧ D < ⊤ ∧ F < ⊤ ∧
      b * F.toReal + a * (C.toReal + 1/2 * D.toReal) ≤ P.toReal - A.toReal := by
  have hlt := h.trans_lt hp
  obtain ⟨hu,hf⟩ := ENNReal.add_lt_top.mp hlt
  obtain ⟨hA,hv⟩ := ENNReal.add_lt_top.mp hu
  have finite_factor {x y : ℝ≥0∞} (hx : 0 < x) (hm : x*y < ⊤) : y < ⊤ := by
    by_contra! h'
    rw [top_unique h',ENNReal.mul_top hx.ne'] at hm
    exact (lt_irrefl _ hm)
  have ht := finite_factor (ENNReal.ofReal_pos.mpr ha) hv
  obtain ⟨hC,hD⟩ := ENNReal.add_lt_top.mp ht
  refine ⟨hA,hC,finite_factor (by norm_num : (0:ℝ≥0∞) < 1/2) hD,
    finite_factor (ENNReal.ofReal_pos.mpr hb) hf,?_⟩
  have h' := ENNReal.toReal_mono hp.ne h
  rw [ENNReal.toReal_add hu.ne hf.ne, ENNReal.toReal_add hA.ne hv.ne,
    ENNReal.toReal_mul, ENNReal.toReal_add hC.ne hD.ne,
    ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal ha.le, ENNReal.toReal_ofReal hb.le, ENNReal.toReal_div,
    ENNReal.toReal_one, ENNReal.toReal_ofNat] at h'
  rw [le_sub_iff_add_le',add_comm (b * _),← add_assoc]
  exact h'

theorem inverse_integrable_of_lintegral (hH : Measurable H)
    (hh : ∀ᵐ y ∂volume.restrict E, HessianAt ψ (H y) y)
    (hfin : (∫⁻ y in E, ENNReal.ofReal (inverseCost (gradient ψ y) (H y))) < ⊤) :
    IntegrableOn (fun y => inverseCost (gradient ψ y) (H y)) E volume ∧
      (∫ y in E, inverseCost (gradient ψ y) (H y)) =
        (∫⁻ y in E, ENNReal.ofReal (inverseCost (gradient ψ y) (H y))).toReal := by
  have hm : AEStronglyMeasurable (fun y => inverseCost (gradient ψ y) (H y))
      (volume.restrict E) :=
    ((inverseCost_continuous _).measurable.comp
      ((gradient_measurable _).prodMk hH)).aestronglyMeasurable
  have hn : 0 ≤ᵐ[volume.restrict E] fun y => inverseCost (gradient ψ y) (H y) := by
    filter_upwards [hh] with y hy
    have hs : (H y).toLinearMap.IsSymmetric := hy.2.2.2.1
    exact (nonneg_trace_and_cost hs (fun z => by rw [real_inner_comm]; exact hy.2.2.1 z) _).2
  exact ⟨⟨hm,(hasFiniteIntegral_iff_ofReal hn).mpr hfin⟩,integral_eq_lintegral_of_nonneg_ae hn hm⟩

end Crossing.Contact
end
