module

public import Frontier.ShearPerimeter
public import Frontier.ShearPotential

@[expose] public section

/-! Quadratic upper variation for volume-preserving shears of a minimizing
body. One-sided increments are controlled using minimality at the other sign. -/
open Set Filter MeasureTheory Metric LiMath.Analysis
open scoped Topology ContDiff NNReal ENNReal Pointwise RealInnerProductSpace
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K E : Set (Model.X n)} {u v x y : Model.X n} {t a b m : ℝ}
variable {g : Model.X n → ℝ} {V : ℝ}

theorem shear_admissible (hk : Model.body K) (ha : Model.adm V K)
    (hu : ‖u‖ = 1) (h : inner ℝ u v = 0) (t : ℝ) :
    Model.adm V (shearEquiv h t '' K) := by
  have hS := shear_body hk h t
  exact ⟨ha.1,⟨hS.1.measurableSet,body_perimeter_lt_top hS⟩,
    (shear_volume hu h t hk.1).trans ha.2.2⟩

theorem shear_energy_upper (hg : Model.potential g) (hk : Model.body K)
    (hm : Model.minimizer g V K) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (h : inner ℝ u v = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in 𝓝[>] (0:ℝ), Model.energy g (shearEquiv h t '' K) ≤
      Model.energy g K + ((C * t^2 : ℝ) : EReal) := by
  obtain ⟨C,hC,hp⟩ := shear_pair_potential hk hg.1 hu hv h
  refine ⟨C + (Model.perimeter K).toReal + 1,by positivity,?_⟩
  filter_upwards [hp] with t ht
  have hs := shear_pair_perimeter hk hu hv h t
  have he (s : ℝ) := energy_eq_real_bounded (shear_admissible hk hm.1 hu h s).2.1
    (shear_body hk h s).1.isBounded hg
  have heK := energy_eq_real_bounded hm.1.2.1 hk.1.isBounded hg
  have hl := hm.2.2.2 _ (shear_admissible hk hm.1 hu h (-t))
  rw [heK,he (-t), EReal.coe_le_coe_iff] at hl
  rw [he t,heK,← EReal.coe_add,EReal.coe_le_coe_iff]
  linarith only [hs,ht,hl,sq_nonneg t]

theorem power_two_obstruction {p c d : ℝ} (hp2 : p < 2)
    (hc : 0 < c) (hd : 0 < d) (C : ℝ) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), C * t^2 < c * (d*t) ^ p := by
  have hl : Tendsto (fun t : ℝ => C * t ^ ((2:ℝ)-p)) (𝓝[>] 0) (𝓝 0) := by
    have hx : Continuous (fun t : ℝ => C * t ^ ((2:ℝ)-p)) :=
      continuous_const.mul (continuous_id.rpow_const (fun _ => Or.inr (by linarith)))
    simpa only [Real.zero_rpow (sub_ne_zero.mpr hp2.ne'),mul_zero] using
      (hx.continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  filter_upwards [hl.eventually (gt_mem_nhds (mul_pos hc (Real.rpow_pos_of_pos hd p))),
      self_mem_nhdsWithin] with t ht ht0
  change 0 < t at ht0
  rw [Real.rpow_sub ht0, Real.rpow_two,← mul_div_assoc, div_lt_iff₀ (Real.rpow_pos_of_pos ht0 p)] at ht
  rw [Real.mul_rpow hd.le ht0.le, ← mul_assoc]
  exact ht

end Crossing.Contact
end
