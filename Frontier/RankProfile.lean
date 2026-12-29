module

public import Frontier.RankKernel
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

open Set Filter
open scoped Topology
noncomputable section
namespace Crossing.Contact

def rankProfile (d : ℕ) (R ε t : ℝ) := max (R-t) 0 / max t ε ^ d

variable {d : ℕ} {R ε t : ℝ}

theorem rankProfile_lip (d : ℕ) (R : ℝ) (he : 0 < ε) :
    LocallyLipschitz (rankProfile d R ε) := by
  let b : ℝ → ℝ × ℝ := fun t => (max (R-t) 0,max t ε)
  let a : ℝ × ℝ → ℝ := fun z => z.1 / z.2 ^ d
  have hb : LocallyLipschitz b :=
    (((LipschitzWith.const R).locallyLipschitz.sub LipschitzWith.id.locallyLipschitz).max
      (LipschitzWith.const 0).locallyLipschitz).prodMk
      (LipschitzWith.id.locallyLipschitz.max (LipschitzWith.const ε).locallyLipschitz)
  intro t
  have hn : (b t).2 ^ d ≠ 0 :=
    (pow_pos (he.trans_le (le_max_right t ε)) d).ne'
  have hd : ContDiffAt ℝ 1 a (b t) :=
    contDiffAt_fst.div (contDiffAt_snd.pow d) hn
  obtain ⟨K,U,hU,hK⟩ := hd.exists_lipschitzOnWith
  obtain ⟨L,V,hV,hL⟩ := hb t
  refine ⟨K*L, V ∩ b ⁻¹' U, inter_mem hV (hb.continuous.continuousAt hU), ?_⟩
  exact hK.comp (hL.mono inter_subset_left) (fun _ hx => hx.2)

theorem rankProfile_small (d : ℕ) (he : 0 < ε) (ht : t < ε) (hR : t < R) :
    ∃ l, HasDerivAt (rankProfile d R ε) l t ∧ l ≤ 0 := by
  have h := ((hasDerivAt_id' t).const_sub R).div_const (ε ^ d)
  refine ⟨_,h.congr_of_eventuallyEq ?_, div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)⟩
  filter_upwards [gt_mem_nhds ht, gt_mem_nhds hR] with x hx hx'
  simp only [rankProfile,max_eq_left (sub_nonneg.mpr hx'.le),max_eq_right hx.le]

theorem rankProfile_large (hd : 1 ≤ d) (hR : R ≤ 1) (he : 0 < ε) (ht : ε < t)
    (hr : t < R) : ∃ l, HasDerivAt (rankProfile d R ε) l t ∧
      1 ≤ -t*l-(d:ℝ)*rankProfile d R ε t ∧
      t*rankProfile d R ε t ≤ R*(-t*l-(d:ℝ)*rankProfile d R ε t) := by
  have hpos := he.trans ht
  have h := ((hasDerivAt_id' t).const_sub R).div ((hasDerivAt_id' t).pow d)
    (by exact (pow_pos hpos d).ne')
  let l := (-1*t^d-(R-t)*(d*t^(d-1)*1))/(t^d)^2
  have hq : rankProfile d R ε t = (R-t)/t^d := by
    rw [rankProfile,max_eq_left (sub_nonneg.mpr hr.le),max_eq_left ht.le]
  have hc : -t*l-(d:ℝ)*rankProfile d R ε t = t / t^d := by
    rw [hq]
    unfold l
    have hp : t ^ d = t ^ (d-1) * t := (pow_sub_one_mul (by omega) t).symm
    rw [hp]
    field_simp
    ring
  refine ⟨l,h.congr_of_eventuallyEq ?_,?_⟩
  · filter_upwards [lt_mem_nhds ht, gt_mem_nhds hr] with x hx hx'
    simp only [rankProfile, max_eq_left (sub_nonneg.mpr hx'.le),max_eq_left hx.le,
      Pi.div_apply,Pi.pow_apply]
  rw [hc,hq]
  constructor
  · rw [le_div_iff₀ (pow_pos hpos d),one_mul]
    simpa only [pow_one] using pow_le_pow_of_le_one hpos.le (hr.le.trans hR) hd
  · rw [← mul_div_assoc, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg t]) (by positivity)

end Crossing.Contact
end
