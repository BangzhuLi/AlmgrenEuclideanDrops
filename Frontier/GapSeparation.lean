module

public import Frontier.GapCoercivity
public import Frontier.GapPerimeterSquare
public import Frontier.ProfileTransfer

@[expose] public section

/-! A gap uniformly separated from zero away from the translation orbit.
The constants depend on the chosen threshold. No assertion of uniform
quadratic growth as the threshold shrinks is made. -/
open Set Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K : Set (Model.X n)} {g : Model.X n → ℝ} {v ε : ℝ}

theorem gap_uniform_separation
    (hn : 2 ≤ n) (hv : 0 < v) (hg : Model.potential g) (hm : Model.convexMin g v K)
    (hε : 0 < ε) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ E : Set (Model.X n), Model.adm v E → IntegrableOn id E →
      ε ≤ Model.asymmetry K E → ρ ≤ Model.gap g K E := by
  obtain ⟨ρ,hρ,h⟩ := gap_small_asymmetry_of_perimeter hn hv hg hm
    ((Model.perimeter K).toReal + Model.correlation g K K + 1) hε
  refine ⟨min ρ 1,lt_min hρ zero_lt_one,?_⟩
  intro E he hi hfar
  by_contra! hh
  have hp := perimeter_le_of_gap_le (by omega : 1 ≤ n) hv hg hm he hi
    (hh.le.trans (min_le_right _ _))
  exact not_lt.mpr hfar (h E he hi hp (hh.trans_le (min_le_left _ _)))

theorem gap_quadratic_away
    (hn : 2 ≤ n) (hv : 0 < v) (hg : Model.potential g) (hm : Model.convexMin g v K)
    (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ E : Set (Model.X n), Model.adm v E → IntegrableOn id E →
      ε ≤ Model.asymmetry K E → c * (Model.asymmetry K E)^2 ≤ Model.gap g K E := by
  obtain ⟨ρ,hρ,h⟩ := gap_uniform_separation hn hv hg hm hε
  refine ⟨ρ / (2*v)^2,by positivity,?_⟩
  intro E he hi hfar
  have hvol := he.2.2.trans hm.2.1.symm
  have hf := he.2.2.trans_ne ENNReal.ofReal_ne_top
  have hvE : volume.real E = v := by rw [measureReal_def,he.2.2,ENNReal.toReal_ofReal hv.le]
  have hα : Model.asymmetry K E ≤ 2 * v :=
    (translate_asymmetry_bound hm.1 he.2.1.1 hvol 0).trans
      (mul_le_mul_of_nonneg_left ((measureReal_mono sdiff_subset hf).trans_eq hvE)
        (by norm_num))
  refine le_trans ?_ (h E he hi hfar)
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (asymmetry_nonneg _ _) hα 2)
    (by positivity : 0 ≤ ρ / (2*v)^2)).trans_eq ?_
  exact div_mul_cancel₀ _ (by positivity)

end Crossing.Contact
end
