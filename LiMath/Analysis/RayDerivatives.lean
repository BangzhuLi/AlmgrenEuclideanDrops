module

public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Tactic.Linarith

@[expose] public section

open Filter Set
open scoped Topology ContDiff
noncomputable section
namespace LiMath.Analysis

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {G : X × X → X} {p y e : X}

private def rayJet (G : X × X → X) (y e : X) (k : ℕ) (t : ℝ) :=
  iteratedFDeriv ℝ k G (y,t • e) (fun _ => (0,e))

private theorem rayJet_deriv {t : ℝ} (h : ContDiffAt ℝ 4 G (y,t • e))
    (k : ℕ) (hk : (k : ℕ∞ω) < 4) :
    HasDerivAt (rayJet G y e k) (rayJet G y e (k+1) t) t := by
  have hp : HasDerivAt (fun s : ℝ => (y,s • e)) (0,e) t := by
    simpa using ((hasFDerivAt_const (𝕜 := ℝ) y t).prodMk
      ((hasFDerivAt_id (𝕜 := ℝ) t).smul_const e)).hasDerivAt
  have hd := (h.differentiableAt_iteratedFDeriv hk).hasFDerivAt.continuousMultilinear_apply_const
    (fun _ => ((0:X),e))
  unfold rayJet
  rw [iteratedFDeriv_succ_apply_left]
  exact hd.comp_hasDerivAt t hp

private theorem norm_rayJet_le {t : ℝ} (he : ‖e‖ ≤ 1) (k : ℕ) :
    ‖rayJet G y e k t‖ ≤ ‖iteratedFDeriv ℝ k G (y,t • e)‖ := by
  have he' : ‖((0:X),e)‖ ≤ 1 := by
    rw [Prod.norm_def, norm_zero]
    exact max_le zero_le_one he
  refine ((iteratedFDeriv ℝ k G (y,t • e)).le_opNorm (fun _ => ((0:X),e))).trans ?_
  apply mul_le_of_le_one_right (norm_nonneg _)
  rw [Finset.prod_const]
  exact pow_le_one₀ (norm_nonneg _) he'

/-- Joint fourth-order smoothness near the zero section gives one radius
and one derivative bound for every nearby base point and every direction
of norm at most one. No compactness of the unit ball is needed. -/
theorem uniform_ray_derivatives (h : ContDiffAt ℝ 4 G (p,0)) :
    ∃ r B : ℝ, 0 < r ∧ ∀ y : X, ‖y-p‖ < r → ∀ e : X, ‖e‖ ≤ 1 →
      ∃ V A J L : ℝ → X, ∀ t : ℝ, |t| < 2*r →
        HasDerivAt (fun s : ℝ => G (y,s • e)) (V t) t ∧
        HasDerivAt V (A t) t ∧ HasDerivAt A (J t) t ∧ HasDerivAt J (L t) t ∧
        ‖V t‖ ≤ B ∧ ‖J t‖ ≤ B ∧ ‖L t‖ ≤ B := by
  let b := fun (k : ℕ) (q : X × X) => ‖iteratedFDeriv ℝ k G q‖
  let B := fun q => max (b 1 q) (max (b 3 q) (b 4 q))
  have hc (k : ℕ) (hk : (k : ℕ∞ω) ≤ 4) : ContinuousAt (b k) (p,0) :=
    (h.continuousAt_iteratedFDeriv hk).norm
  have hb : ContinuousAt B (p,0) :=
    (hc 1 (by decide)).max ((hc 3 (by decide)).max (hc 4 (by decide)))
  have hn : ∀ᶠ q in 𝓝 (p,(0:X)), ContDiffAt ℝ 4 G q ∧ B q < B (p,0) + 1 :=
    (h.eventually (by decide)).and (hb.eventually_lt continuousAt_const (lt_add_one _))
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp hn
  refine ⟨δ / 2, B (p,0) + 1, half_pos hδ, ?_⟩
  intro y hy e he
  refine ⟨rayJet G y e 1,rayJet G y e 2,rayJet G y e 3,rayJet G y e 4,?_⟩
  intro t ht
  have hmem : (y,t • e) ∈ Metric.ball (p,(0:X)) δ := by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    constructor
    · rw [dist_eq_norm]
      exact hy.trans (half_lt_self hδ)
    · rw [dist_zero_right,norm_smul,Real.norm_eq_abs]
      exact (mul_le_of_le_one_right (abs_nonneg t) he).trans_lt (by linarith only [ht])
  obtain ⟨hq,hbq⟩ := hball hmem
  have hstep := rayJet_deriv hq
  have hB : B (y,t • e) ≤ B (p,0) + 1 := hbq.le
  unfold B at hB
  rw [max_le_iff,max_le_iff] at hB
  refine ⟨?_,hstep 1 (by decide),hstep 2 (by decide),hstep 3 (by decide),
    (norm_rayJet_le he 1).trans hB.1, (norm_rayJet_le he 3).trans hB.2.1,
    (norm_rayJet_le he 4).trans hB.2.2⟩
  have hz : rayJet G y e 0 = fun s : ℝ => G (y,s • e) :=
    funext fun _ => iteratedFDeriv_zero_apply _
  rw [← hz]
  exact hstep 0 (by decide)

end LiMath.Analysis
end
