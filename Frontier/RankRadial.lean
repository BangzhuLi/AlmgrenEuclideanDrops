module

public import Frontier.RankProfile
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

open Set Filter MeasureTheory
open scoped Topology Interval
noncomputable section
namespace Crossing.Contact

variable {d : ℕ} {R ε : ℝ}

theorem exists_rank_kernel (hd : 1 ≤ d) (hR : R ≤ 1) (he : 0 < ε) (heR : ε < R) :
    ∃ φ q, RankKernel d R ε φ q := by
  let q := rankProfile d R ε
  let f : ℝ → ℝ := fun s => s * q s
  let φ : ℝ → ℝ := fun t => ∫ s in t..R, f s
  have hq : LocallyLipschitz q := rankProfile_lip d R he
  have hf : Continuous f := continuous_id.mul hq.continuous
  have hder (t : ℝ) : HasDerivAt φ (-(t*q t)) t :=
    intervalIntegral.integral_hasDerivAt_left (hf.intervalIntegrable _ _)
      hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt
  have hφ : ContDiff ℝ 1 φ := by
    refine contDiff_one_iff_deriv.mpr ⟨fun t => (hder t).differentiableAt,?_⟩
    rw [show deriv φ = -f from funext fun t => (hder t).deriv]
    exact hf.neg
  have hzero (t : ℝ) (ht : R ≤ t) : q t = 0 := by
    simp only [q,rankProfile,max_eq_right (sub_nonpos.mpr ht),zero_div]
  have hz (t : ℝ) (ht : R ≤ t) : φ t = 0 ∧ q t = 0 := by
    refine ⟨?_,hzero t ht⟩
    refine (intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) ?_).trans
      intervalIntegral.integral_zero
    intro u hu
    rw [uIcc_of_ge ht] at hu
    exact show u * q u = 0 by rw [hzero u hu.1,mul_zero]
  have hn (s : ℝ) : 0 ≤ q s :=
    div_nonneg (le_max_right _ _) (pow_nonneg (le_max_of_le_right he.le) _)
  have hφle (t : ℝ) (ht : 0 ≤ t) (hr : t ≤ R) (C : ℝ) (hc : 0 ≤ C)
      (hb : ∀ s ∈ Icc t R, s*q s ≤ C) : φ t ≤ C := by
    refine (intervalIntegral.integral_mono_on hr (hf.intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _) hb).trans ?_
    rw [intervalIntegral.integral_const,smul_eq_mul]
    exact mul_le_of_le_one_left hc (by linarith)
  refine ⟨φ,q,hφ.locallyLipschitz,hq,hz,?_,fun t _ _ => hder t,?_,?_⟩
  · intro t ht
    refine ⟨?_,hn t⟩
    by_cases h : t ≤ R
    · exact intervalIntegral.integral_nonneg h fun x hx => mul_nonneg (ht.trans hx.1) (hn x)
    · exact (hz t (le_of_not_ge h)).1.ge
  · intro t ht hte
    have hr := hte.trans heR
    have hglob (s : ℝ) (hs : 0 ≤ s) : q s ≤ 1/ε^d := by
      have hb : max (R-s) 0 ≤ 1 := max_le (by linarith) zero_le_one
      exact div_le_div₀ zero_le_one hb (pow_pos he d)
        (pow_le_pow_left₀ he.le (le_max_right _ _) d)
    refine ⟨hφle t ht.le hr.le _ (by positivity) ?_,hglob t ht.le,rankProfile_small d he hte hr⟩
    intro s hs
    exact (mul_le_of_le_one_left (hn s) (hs.2.trans hR)).trans (hglob s (ht.le.trans hs.1))
  · intro t ht hr
    have hp := he.trans ht
    refine ⟨hφle t hp.le hr.le _ (mul_nonneg hp.le (hn t)) ?_,rankProfile_large hd hR he ht hr⟩
    intro s hs
    have hrepr (x : ℝ) (hx : t ≤ x) (hxR : x ≤ R) :
        x * q x = (R-x) / x^(d-1) := by
      have hx0 := hp.trans_le hx
      rw [show q x = (R-x)/x^d by
        simp only [q,rankProfile,max_eq_left (sub_nonneg.mpr hxR),max_eq_left (ht.le.trans hx)] ]
      rw [← pow_sub_one_mul (by omega : d ≠ 0) x]
      field_simp
    rw [hrepr s hs.1 hs.2,hrepr t le_rfl hr.le]
    exact div_le_div₀ (sub_nonneg.mpr hr.le) (sub_le_sub_left hs.1 R)
      (pow_pos hp _) (pow_le_pow_left₀ hp.le hs.1 _)

end Crossing.Contact
end
