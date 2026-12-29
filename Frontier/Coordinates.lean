module

public import Frontier.Roof
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Analysis.InnerProductSpace.Continuous
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-! The regularized coordinates of §4 from the §3 minorant and a
Lipschitz family of supporting slopes on the closed body. -/
open Set
open scoped NNReal
noncomputable section
namespace Crossing.Jacobian
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {K : Set X} {δ : ℝ} {F : X → ℝ} {u : X → X} {L : ℝ≥0}

def height (F : X → ℝ) (δ : ℝ) (x : X) : ℝ :=
  Real.sqrt (-2 * F x - ‖x‖^2 + δ^2)

def slope (F : X → ℝ) (u : X → X) (δ : ℝ) (x : X) : X :=
  (height F δ x)⁻¹ • (x + u x)

theorem coordinate_bounds (hk : IsCompact K) (hδ : 0 < δ)
    (hm : ∀ x ∈ K, F x ≤ -(‖x‖^2) / 2)
    (hF : ∀ x ∈ K, ∀ y ∈ K, F x + inner ℝ (u x) (y - x) ≤ F y)
    (hu : LipschitzOnWith L u K) :
    let s := height F δ
    let p := slope F u δ
    (∀ x ∈ K, s x ^ 2 = -2 * F x - ‖x‖^2 + δ^2) ∧
    (∀ x ∈ K, δ ≤ s x) ∧
    (∀ x ∈ K, s x • p x = x + u x) ∧
    ∃ (c : ℝ) (C D : ℝ≥0), 0 < c ∧ (∀ x ∈ K, c * s x ≤ 1) ∧
      (∀ x ∈ K, ‖p x‖ ≤ C) ∧ LipschitzOnWith D p K := by
  intro s p
  have hsq (x : X) (hx : x ∈ K) : s x ^ 2 = -2 * F x - ‖x‖^2 + δ^2 :=
    Real.sq_sqrt (by nlinarith [hm x hx])
  have hs (x : X) (hx : x ∈ K) : δ ≤ s x := by
    have h0 : 0 ≤ s x := Real.sqrt_nonneg _
    nlinarith [hm x hx, hsq x hx]
  have hpos (x : X) (hx : x ∈ K) := hδ.trans_le (hs x hx)
  have hp (x : X) (hx : x ∈ K) : s x • p x = x + u x :=
    smul_inv_smul₀ (hpos x hx).ne' _
  obtain ⟨B, hB⟩ := hk.exists_bound_of_continuousOn
    (show ContinuousOn (fun x => x + u x) K from continuousOn_id.add hu.continuousOn)
  let C := Real.toNNReal (B / δ)
  have hc (x : X) (hx : x ∈ K) : ‖p x‖ ≤ (C : ℝ) := by
    apply le_trans _ (Real.le_coe_toNNReal _)
    rw [le_div_iff₀ hδ, mul_comm]
    calc
      δ * ‖p x‖ ≤ s x * ‖p x‖ := mul_le_mul_of_nonneg_right (hs x hx) (norm_nonneg _)
      _ = ‖s x • p x‖ := by rw [norm_smul, Real.norm_of_nonneg (hpos x hx).le]
      _ ≤ B := by rw [hp x hx]; exact hB x hx
  have hstep (x : X) (hx : x ∈ K) (y : X) (hy : y ∈ K) :
      s y - s x ≤ (C : ℝ) * dist x y := by
    have hz := roof_support hF hsq hpos (ε := 0) (by simp) hp x hx y hy
    simp only [zero_div, zero_mul, sub_zero, zero_smul] at hz
    have hh : |inner ℝ (p x) (y - x)| ≤ C * dist x y := by
      rw [dist_comm, dist_eq_norm]
      exact (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (hc x hx) (norm_nonneg _))
    linarith [(abs_le.mp hh).1]
  have hsl : LipschitzOnWith C s K := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    rw [Real.dist_eq, abs_sub_comm]
    apply abs_le.mpr
    have h := hstep y hy x hx
    rw [dist_comm] at h
    exact ⟨by linarith, hstep x hx y hy⟩
  obtain ⟨T, hT⟩ := hk.exists_bound_of_continuousOn hsl.continuousOn
  let c := (|T| + 1)⁻¹
  refine ⟨hsq, hs, hp, c, C, Real.toNNReal ((1 + L + (C : ℝ)^2) / δ),
    by unfold c; positivity, ?_, hc, ?_⟩
  · intro x hx
    rw [show c = _ from rfl, inv_mul_le_iff₀ (by positivity : 0 < |T| + 1)]
    have ht := hT x hx
    rw [Real.norm_of_nonneg (hpos x hx).le] at ht
    linarith [le_abs_self T]
  · apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    apply le_trans _ (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _) dist_nonneg)
    rw [div_mul_eq_mul_div, le_div_iff₀ hδ, mul_comm]
    have hprod : s x • (p x - p y) =
        (x - y + (u x - u y)) + (s y - s x) • p y := by
      rw [smul_sub, sub_smul, hp x hx, hp y hy]
      abel
    calc
      δ * dist (p x) (p y) ≤ s x * dist (p x) (p y) :=
        mul_le_mul_of_nonneg_right (hs x hx) dist_nonneg
      _ = ‖s x • (p x - p y)‖ := by
        rw [norm_smul, Real.norm_of_nonneg (hpos x hx).le, dist_eq_norm]
      _ ≤ ‖x - y‖ + ‖u x - u y‖ + ‖(s y - s x) • p y‖ := by
        rw [hprod]
        exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ dist x y + L * dist x y + (C * dist x y) * C := by
        rw [norm_smul, ← dist_eq_norm, ← dist_eq_norm, ← dist_eq_norm, dist_comm (s y)]
        exact add_le_add (add_le_add le_rfl (hu.dist_le_mul x hx y hy))
          (mul_le_mul (hsl.dist_le_mul x hx y hy) (hc y hy) (norm_nonneg _) (by positivity))
      _ = _ := by ring

end Crossing.Jacobian
