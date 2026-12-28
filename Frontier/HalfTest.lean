import Frontier.OffStrip

/-! Tests vanishing on an arbitrarily thin normal strip. -/
open Set Filter Metric MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {E : Set (Model.X n)} {x : Model.X n} {ε δ L : ℝ}

theorem reduced_off_strip_six (hn : 1 ≤ n) (he : Model.finitePerimeter E)
    (hv : volume E ≠ ⊤) (hx : x ∈ reducedBoundary E)
    (hd : 0 < δ) (hd' : δ ≤ 1) (hε : 0 < ε) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ A : Set (Model.X n), MeasurableSet A →
      A ⊆ ball x (6*r) →
      ((∀ y ∈ A, y ∈ E ∧ δ*r ≤ inner ℝ (y-x) (outerNormal E x)) ∨
       (∀ y ∈ A, y ∈ Eᶜ ∧ inner ℝ (y-x) (outerNormal E x) ≤ -(δ*r))) →
        volume.real A ≤ ε * r^n := by
  obtain ⟨b,hb,h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (reduced_off_strip hn he hv hx (by positivity : 0 < δ/3) (by linarith)
      (show 0 < ε/3^n by positivity))
  refine mem_nhdsGT_iff_exists_Ioo_subset.mpr ⟨b/3,div_pos (show 0 < b from hb) (by norm_num : (0:ℝ) < 3),?_⟩
  intro r hr A hm ha hs
  have ht := h (show 3*r ∈ Ioo 0 b from ⟨by linarith [hr.1],by linarith [hr.2]⟩) A hm
  rw [show 2*(3*r) = 6*r by ring,show δ/3*(3*r) = δ*r by ring,
    mul_pow,← mul_assoc,div_mul_cancel₀ _ (show (3:ℝ)^n ≠ 0 by positivity)] at ht
  exact ht ha hs

theorem reduced_plateau_test (hn : 1 ≤ n) (he : Model.finitePerimeter E)
    (hv : volume E ≠ ⊤) (hx : x ∈ reducedBoundary E)
    (hd : 0 < δ) (hd' : δ ≤ 1) (hL : 0 < L) (hε : 0 < ε) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ D : Model.X n → ℝ, Measurable D → Integrable D volume →
      Function.support D ⊆ ball x (6*r) →
      (∀ y, |inner ℝ (outerNormal E x) (y-x)| < δ*r → D y = 0) →
      (∀ y, ‖D y‖ ≤ L/r) →
      |(∫ y in E, D y) - (∫ y in {y | inner ℝ (outerNormal E x) (y-x) < 0}, D y)| ≤
        ε * r^(n-1) := by
  let H := {y | inner ℝ (outerNormal E x) (y-x) < 0}
  have hm : MeasurableSet H := (isOpen_lt (by fun_prop :
    Continuous fun y => inner ℝ (outerNormal E x) (y-x)) continuous_const).measurableSet
  filter_upwards [self_mem_nhdsWithin,reduced_off_strip_six hn he hv hx hd hd'
    (show 0 < ε/(2*L) by positivity)] with r hr ht
  change 0 < r at hr
  intro D hD hi hs hz hu
  let A := (E \ H) ∩ Function.support D
  let B := (H \ E) ∩ Function.support D
  have hA : MeasurableSet A := (he.1.diff hm).inter (hD (measurableSet_singleton (0:ℝ)).compl)
  have hB : MeasurableSet B := (hm.diff he.1).inter (hD (measurableSet_singleton (0:ℝ)).compl)
  have ha : A ⊆ ball x (6*r) := inter_subset_right.trans hs
  have hb : B ⊆ ball x (6*r) := inter_subset_right.trans hs
  have heq : (∫ y in E, D y) - (∫ y in H, D y) = (∫ y in A, D y) - (∫ y in B, D y) := by
    rw [← integral_indicator he.1,← integral_indicator hm,← integral_indicator hA,
      ← integral_indicator hB,← integral_sub (hi.indicator he.1) (hi.indicator hm),
      ← integral_sub (hi.indicator hA) (hi.indicator hB)]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    by_cases hy : D y = 0
    · simp [Set.indicator,hy]
    have hys : y ∈ Function.support D := hy
    by_cases hyE : y ∈ E <;> by_cases hyH : y ∈ H <;> simp [A,B,hyE,hyH,hys]
  have h1 := ht A hA ha <| Or.inl <| by
    intro y hy
    refine ⟨hy.1.1,?_⟩
    have hm' : 0 ≤ inner ℝ (outerNormal E x) (y-x) := not_lt.mp hy.1.2
    rw [real_inner_comm]
    exact le_of_not_gt fun ht' => hy.2 (hz y (by rwa [abs_of_nonneg hm']))
  have h2 := ht B hB hb <| Or.inr <| by
    intro y hy
    refine ⟨hy.1.2,?_⟩
    have hm' : inner ℝ (outerNormal E x) (y-x) < 0 := hy.1.1
    rw [real_inner_comm]
    by_contra! ht'
    exact hy.2 (hz y (by rw [abs_of_neg hm'];linarith))
  rw [heq,← Real.norm_eq_abs]
  have hest (S : Set (Model.X n)) (hS : S ⊆ ball x (6*r))
      (hh : volume.real S ≤ ε/(2*L)*r^n) : ‖∫ y in S, D y‖ ≤ ε/2 * r^(n-1) := by
    refine (norm_setIntegral_le_of_norm_le_const (μ := volume)
      ((measure_mono hS).trans_lt (lt_top_iff_ne_top.mpr measure_ball_ne_top))
      (fun y _ => hu y)).trans ?_
    refine (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ L/r)).trans_eq ?_
    have hp : r * r^(n-1) = r^n := by rw [← pow_succ',Nat.sub_add_cancel hn]
    rw [← hp]
    field_simp
  exact (norm_sub_le _ _).trans (by linarith [hest A ha h1,hest B hb h2])

end Crossing.Contact
end
