import Frontier.DirectionalChoice

/-! Integrating the better of two scores gains at least a fixed
multiple of the distance from the target barycenter. -/
open Set Filter MeasureTheory
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K E : Set (Model.X n)} {p : Model.X n → Model.X n} {a v : ℝ}

theorem integrated_score_choice (hk : IsCompact K) (hp : Continuous p)
    (hb : ∀ u, (∫ x in K, inner ℝ (p x) u) = 0)
    (ha : ∀ u, a * ‖u‖ ≤ ∫ x in K, |inner ℝ (p x) u|)
    (he : IntegrableOn id E) (hv : 0 < v) (hvol : volume.real E = v)
    (y : Model.X n)
    (hi : Integrable (fun z => max (inner ℝ (p z.1) y) (inner ℝ (p z.1) z.2))
      ((volume.restrict K).prod (volume.restrict E))) :
    v * (a * ‖y - Model.center E‖ / 2) ≤
      ∫ z, max (inner ℝ (p z.1) y) (inner ℝ (p z.1) z.2)
        ∂(volume.restrict K).prod (volume.restrict E) := by
  have h (u : Model.X n) : Integrable (fun x => inner ℝ (p x) u) (volume.restrict K) :=
    (hp.inner continuous_const).continuousOn.integrableOn_compact hk
  let c := Model.center E
  have h1 := h c
  have h2 := h (y-c)
  have h3 := (h2.abs.add h2).div_const 2
  have h4 := (h1.add h3).const_mul v
  simp only [Pi.add_apply] at h3 h4
  rw [integral_prod _ hi]
  refine le_trans ?_ (integral_mono h4 hi.integral_prod_left
    (fun x => score_choice_bound he hv hvol (p x) y))
  rw [integral_const_mul,integral_add h1 h3,integral_div,integral_add h2.abs h2,hb,hb,
    add_zero,zero_add]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (ha _) (by norm_num)) hv.le

end Crossing.Contact
end
