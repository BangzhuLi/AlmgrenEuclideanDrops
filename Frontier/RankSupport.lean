module

public import Frontier.RankCenter

@[expose] public section

/-! Exact conditional endpoint for the global one-sided quadratic support.
The remaining input is the mean inequality on finite differences. -/
open Set Filter Metric MeasureTheory MeasureTheory.Measure LiMath.Analysis
open scoped Topology ContDiff NNReal ENNReal
noncomputable section
namespace Crossing.Contact

variable {T : Type*} [NormedAddCommGroup T] [InnerProductSpace ℝ T] [FiniteDimensional ℝ T]
  {U : T → ℝ} {x y z : T} {L C : ℝ≥0} {R : ℝ}

variable {n : ℕ} {K : Set (Model.X n)} {g : Model.X n → ℝ}
  {p q x₀ y₀ u : Model.X n} {r M c : ℝ} {a b : tangentSpace u}


theorem RankMean.quadratic_support (h : RankMean K R M)
    (hn : 1 ≤ n) (hk : Model.body K) (hr : 0 < r) (hi : InnerSpheres K r)
    (hR : 0 < R) (hR' : R ≤ r/16) (hM : 0 < M) :
    ∃ c : ℝ, 0 < c ∧ QuadraticSupport K c := by
  obtain ⟨k,hk',hk₀⟩ := h.centered_square hn hk hr hi hR hR' hM
  obtain ⟨d,hd,hgap⟩ := h.separation hk hr hi hR hR' (by positivity : 0 < R/4)
  obtain ⟨N,hN⟩ := hk.1.isBounded.exists_norm_le
  let B := 2*|N|+1
  have hB : 0 < B := by unfold B; positivity
  let C := max (4/k+B) (B^2/d)
  have hC : 0 < C := (show 0 < 4/k+B by positivity).trans_le (le_max_left _ _)
  refine ⟨C⁻¹,inv_pos.mpr hC,?_⟩
  intro p u ho y hy
  rw [inv_mul_le_iff₀ hC]
  unfold C
  let γ := inner ℝ u (p-y)
  have hγ : 0 ≤ γ := by unfold γ; rw [← neg_sub,inner_neg_right]; exact neg_nonneg.mpr (ho.2.2 _ hy)
  have hbound : ‖y-p‖ ≤ B := by
    apply (norm_sub_le _ _).trans
    unfold B
    linarith only [hN p ho.1,hN y hy,le_abs_self N]
  by_cases hsmall : ‖y-p‖ ≤ R/4
  · obtain ⟨q,w,b,s,t,hq,hs,ht,hle,hp,hy',he⟩ := rank_center_pair hn hk ho hy
    have hb : ‖b‖ ≤ R/8 := by
      apply le_of_sq_le_sq _ (by positivity)
      linarith only [he,pow_le_pow_left₀ (norm_nonneg _) hsmall 2,sq_nonneg (s-t)]
    have hmem : q + (b : Model.X n) - s • w ∈ K := by rw [← hp]; exact ho.1
    have h₂ : k*‖b‖^2 ≤ γ :=
      (rank_center_bound hq hy hmem hy' (tangentHeight_regular hk hr hi hq).2.2.1
        (hk₀ _ _ hq b hb)).trans hle
    have h₃ : γ ≤ B := by
      have hh := real_inner_le_norm u (p-y)
      rw [ho.2.1,one_mul,norm_sub_rev] at hh
      exact hh.trans hbound
    have hs' : |s-t| ≤ γ := abs_le.mpr
      ⟨by change s+t ≤ γ at hle; linarith only [hs,ht,hle],
       by change s+t ≤ γ at hle; linarith only [hs,ht,hle]⟩
    have h₄ := pow_le_pow_left₀ (abs_nonneg _) hs' 2
    rw [sq_abs] at h₄
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left _ _) hγ)
    have h₅ : 4 * ‖b‖^2 ≤ 4/k * γ := by
      rw [div_mul_eq_mul_div,le_div_iff₀ hk']
      linarith only [h₂]
    linarith only [he,h₅,h₄,mul_le_mul_of_nonneg_right h₃ hγ]
  have hle : d ≤ γ := hgap p u ho y hy (not_le.mp hsmall).le
  refine (pow_le_pow_left₀ (norm_nonneg _) hbound 2).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) hγ)
  rw [div_mul_eq_mul_div,le_div_iff₀ hd]
  exact mul_le_mul_of_nonneg_left hle (sq_nonneg _)

end Crossing.Contact
end
