module

public import Frontier.ShortChord
public import Frontier.ChordEstimate

@[expose] public section

/-! The short chord hypothesis from a local graph with bounds along tangent
rays. No power of the particular chord length occurs in the chart bounds. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Crossing.Contact
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  {K : Set X} {y z : X} {N : X → X} {ρ B : ℝ}

/-- A single chart for all tangent directions of norm at most one. Only
the first, third, and fourth derivatives require a numerical bound. -/
def TangentGraph (K : Set X) (N : X → X) (y : X) (ρ B : ℝ) : Prop :=
  ∃ g : X → X, g 0 = y ∧
    (∀ z ∈ K, Outer K z (N z) → ‖z-y‖ ≤ ρ → g (P (N y) (z-y)) = z) ∧
    ∀ e : X, inner ℝ (N y) e = 0 → ‖e‖ ≤ 1 →
      ∃ V A J L : ℝ → X, V 0 = e ∧ ∀ t : ℝ, |t| < 2*ρ →
        Outer K (g (t • e)) (N (g (t • e))) ∧
        HasDerivAt (fun r : ℝ => g (r • e)) (V t) t ∧
        HasDerivAt V (A t) t ∧ HasDerivAt A (J t) t ∧ HasDerivAt J (L t) t ∧
        ‖V t‖ ≤ B ∧ ‖J t‖ ≤ B ∧ ‖L t‖ ≤ B

/-- The reconstruction equation is only used for the chosen endpoint. -/
theorem chordPath_of_graph_at (g : X → X) (hg0 : g 0 = y)
    (hgz : g (P (N y) (z-y)) = z)
    (hline :
    ∀ e : X, inner ℝ (N y) e = 0 → ‖e‖ ≤ 1 →
      ∃ V A J L : ℝ → X, V 0 = e ∧ ∀ t : ℝ, |t| < 2*ρ →
        Outer K (g (t • e)) (N (g (t • e))) ∧
        HasDerivAt (fun r : ℝ => g (r • e)) (V t) t ∧
        HasDerivAt V (A t) t ∧ HasDerivAt A (J t) t ∧ HasDerivAt J (L t) t ∧
        ‖V t‖ ≤ B ∧ ‖J t‖ ≤ B ∧ ‖L t‖ ≤ B)
    (hn : ‖N y‖ = 1) (hρ : 0 < ρ) (hd : ‖z-y‖ ≤ ρ) :
    ChordPath K N y z B := by
  let s := ‖z-y‖
  let p := P (N y) (z-y)
  have hs : 0 ≤ s := norm_nonneg _
  have hp : ‖p‖ ≤ s := by
    have h : ‖p‖^2 ≤ s^2 := P_contract_sq hn _
    nlinarith only [h, hs]
  let e := s⁻¹ • p
  have het : inner ℝ (N y) e = 0 := by
    rw [show e = s⁻¹ • P (N y) (z-y) from rfl, real_inner_smul_right, P_tangent hn, mul_zero]
  have he : ‖e‖ ≤ 1 := by
    rw [show e = s⁻¹ • p from rfl, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr hs)]
    by_cases hs0 : s = 0
    · simp [hs0]
    exact (mul_le_mul_of_nonneg_left hp (inv_nonneg.mpr hs)).trans_eq (inv_mul_cancel₀ hs0)
  have hse : s • e = p := by
    by_cases hs0 : s = 0
    · have hp0 := norm_le_zero_iff.mp (hp.trans_eq hs0)
      rw [hs0, zero_smul, hp0]
    exact smul_inv_smul₀ hs0 p
  obtain ⟨V,A,J,L,hv,hjet⟩ := hline e het he
  let c : ℝ → ℝ := fun t => s*t
  let Y : ℝ → X := fun t => g (t • e)
  have hder (t : ℝ) : HasDerivAt c s t := by
    simpa only [mul_one] using (hasDerivAt_id' t).const_mul s
  have hlt (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : |c t| < 2*ρ := by
    rw [abs_of_nonneg (mul_nonneg hs ht.1)]
    exact (mul_le_of_le_one_right hs ht.2).trans_lt
      ((show s ≤ ρ from hd).trans_lt (by linarith only [hρ]))
  have hloc (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : ∀ᶠ r in 𝓝 t, |c r| < 2*ρ :=
    ((hder t).continuousAt.abs).eventually (gt_mem_nhds (hlt t ht))
  refine ⟨Y ∘ c, s • (V ∘ c), s • s • (A ∘ c), s • s • s • (J ∘ c),
    s • s • s • s • (L ∘ c), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Y, c, hg0]
  · simpa only [Function.comp_apply, Y, c, mul_one, hse] using hgz
  · simpa only [Pi.smul_apply, Function.comp_apply, c, mul_zero, hv] using hse
  · filter_upwards [hloc 0 (left_mem_Icc.mpr zero_le_one)] with t ht
    have h := hjet (c t) ht
    exact ⟨h.1, h.2.1.scomp t (hder t)⟩
  · filter_upwards [hloc 1 (right_mem_Icc.mpr zero_le_one)] with t ht
    exact (hjet (c t) ht).1.1
  · intro t ht
    obtain ⟨ho,hY,hV,hA,hJ,h1,h3,h4⟩ := hjet (c t) (hlt t ht)
    refine ⟨ho.1,hY.scomp t (hder t),(hV.scomp t (hder t)).const_smul s,
      ((hA.scomp t (hder t)).const_smul s).const_smul s,
      (((hJ.scomp t (hder t)).const_smul s).const_smul s).const_smul s,?_,?_,?_⟩
    · simp only [Pi.smul_apply, Function.comp_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs]
      exact (mul_le_mul_of_nonneg_left h1 hs).trans_eq (mul_comm s B)
    · simp only [Pi.smul_apply, Function.comp_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs]
      change s * (s * (s * ‖J (c t)‖)) ≤ B*s^3
      rw [← mul_assoc, ← mul_assoc, ← pow_two, ← pow_succ, mul_comm B]
      exact mul_le_mul_of_nonneg_left h3 (pow_nonneg hs _)
    · simp only [Pi.smul_apply, Function.comp_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs]
      change s * (s * (s * (s * ‖L (c t)‖))) ≤ B*s^4
      rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← pow_two, ← pow_succ, ← pow_succ, mul_comm B]
      exact mul_le_mul_of_nonneg_left h4 (pow_nonneg hs _)

theorem chordPath_of_graph (hg : TangentGraph K N y ρ B)
    (hn : ‖N y‖ = 1) (hz : Outer K z (N z)) (hρ : 0 < ρ) (hd : ‖z-y‖ ≤ ρ) :
    ChordPath K N y z B := by
  obtain ⟨g,hg0,hgz,hline⟩ := hg
  exact chordPath_of_graph_at g hg0 (hgz z hz.1 hz hd) hline hn hρ hd

end Crossing.Contact
end
