module

public import Frontier.GapPerimeter
public import Frontier.ExteriorLayer

@[expose] public section

/-! Uniform target perimeter along a family violating a bounded range of
quadratic estimates. No convergence of first moments is required. -/
open Set MeasureTheory
open scoped ENNReal
noncomputable section
namespace Crossing.Contact

variable {n : ℕ} {K E : Set (Model.X n)} {g : Model.X n → ℝ} {v A c : ℝ}

theorem perimeter_le_of_square_obstruction
    (hn : 1 ≤ n) (hv : 0 < v) (hg : Model.potential g)
    (hm : Model.convexMin g v K) (he : Model.adm v E) (hi : IntegrableOn id E)
    (ha : 0 ≤ A) (hc : c ≤ A)
    (hgap : Model.gap g K E ≤ c * (Model.asymmetry K E)^2) :
    (Model.perimeter E).toReal ≤ (Model.perimeter K).toReal +
      Model.correlation g K K + A * (2*v)^2 := by
  have hvol := he.2.2.trans hm.2.1.symm
  have hf := he.2.2.trans_ne ENNReal.ofReal_ne_top
  have hvE : volume.real E = v := by rw [measureReal_def,he.2.2,ENNReal.toReal_ofReal hv.le]
  have hα : Model.asymmetry K E ≤ 2 * v :=
    (translate_asymmetry_bound hm.1 he.2.1.1 hvol 0).trans
      (mul_le_mul_of_nonneg_left ((measureReal_mono sdiff_subset hf).trans_eq hvE)
        (by norm_num))
  exact perimeter_le_of_gap_le hn hv hg hm he hi
    (hgap.trans (mul_le_mul hc (pow_le_pow_left₀ (asymmetry_nonneg _ _) hα 2)
      (sq_nonneg _) ha))

end Crossing.Contact
end
