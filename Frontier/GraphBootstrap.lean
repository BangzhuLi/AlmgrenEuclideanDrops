module

public import Frontier.GraphJetStep
public import Frontier.GraphPDEDerivative
public import Frontier.GraphPDEJet

@[expose] public section

/-! Two interlocking inductions. First, C^(k+1) coefficients and forcing
give local Hölder control of the top derivatives of a C^(k+1) solution.
Second, applying the difference quotient theorem to the differentiated
equations gains one classical derivative. -/
open Set Metric
open scoped ContDiff
noncomputable section
namespace Crossing.Contact

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  {A : X → ((X →L[ℝ] X) →L[ℝ] ℝ)} {V : X → X} {f : X → ℝ} {k : ℕ} {r : ℝ}

theorem graph_level_of_classical (hp : GraphPDE A V f (ball 0 r))
    (ha : ContDiffOn ℝ ((k:ℕ∞ω)+1) A (ball 0 r))
    (hv : ContDiffOn ℝ ((k:ℕ∞ω)+1) V (ball 0 r))
    (hf : ContDiffOn ℝ ((k:ℕ∞ω)+1) f (ball 0 r)) :
    GraphLevel V r k := by
  induction k generalizing V f with
  | zero =>
    simp only [Nat.cast_zero,zero_add] at ha hv hf
    exact ⟨hv,fun _ hs => graph_pde_jet hp ha hv hf hs⟩
  | succ k ih =>
    rw [GraphLevel]
    rw [Nat.cast_succ] at ha hv hf
    have hl : (k:ℕ∞ω)+1 ≤ ((k:ℕ∞ω)+1)+1 := le_add_of_nonneg_right (by simp)
    have h₁ : (1 : ℕ∞ω) ≤ (k:ℕ∞ω)+1 := by simp
    have h₂ : (2 : ℕ∞ω) ≤ ((k:ℕ∞ω)+1)+1 := by
      simpa [one_add_one_eq_two] using add_le_add_left h₁ (1:ℕ∞ω)
    refine ⟨ih hp (ha.of_le hl) (hv.of_le hl) (hf.of_le hl),?_⟩
    intro e _
    have hpc := hp.column isOpen_ball (ha.of_le (h₁.trans hl)) (hv.of_le h₂)
      (hf.of_le (h₁.trans hl)) e
    have hD := hv.fderiv_of_isOpen isOpen_ball le_rfl
    apply ih hpc (ha.of_le hl) (hD.clm_apply contDiffOn_const)
    exact ((hf.fderiv_of_isOpen isOpen_ball le_rfl).clm_apply contDiffOn_const).sub
      (((ha.fderiv_of_isOpen isOpen_ball le_rfl).clm_apply contDiffOn_const).clm_apply hD)

theorem graph_classical_of_level (hp : GraphPDE A V f (ball 0 r))
    (ha : GraphLevel A r k) (hv : GraphLevel V r k) (hf : GraphLevel f r k) :
    ContDiffOn ℝ (((k:ℕ∞ω)+1)+1) V (ball 0 r) := by
  induction k generalizing V f with
  | zero => simpa [one_add_one_eq_two] using graph_jet_step hp ha.first hv.first hf.first
  | succ k ih =>
    have hV := graph_jet_step hp ha.first hv.first hf.first
    have hpc := hp.column isOpen_ball ha.cont hV hf.cont
    have hbase := hv.cont
    rw [GraphLevel] at ha hv hf
    rw [Nat.cast_succ]
    suffices h : ∀ e, ‖e‖ ≤ 1 → ContDiffOn ℝ (((k:ℕ∞ω)+1)+1)
        (graphColumn V e) (ball 0 r) by
      have h' := graph_succ (m := k+1+1) hbase (by simpa only [Nat.cast_succ] using h)
      simpa only [Nat.cast_succ] using h'
    intro e he
    have hdV : GraphLevel (fderiv ℝ V) r k := graph_level_columns hv.2
    exact ih (hpc e) ha.1 (hv.2 e he) ((hf.2 e he).sub ((ha.2 e he).apply hdV))

theorem graph_pde_smooth {C : X → ((X →L[ℝ] X) →L[ℝ] ℝ)} {Q F : X → ℝ}
    (hc : ContDiff ℝ ∞ C) (hq : ContDiff ℝ ∞ Q)
    (hp : GraphPDE (C ∘ V) V (fun x => Q (V x) * F x) (ball 0 r))
    (hF : ∀ k : ℕ, ContDiffOn ℝ ((k:ℕ∞ω)+1) V (ball 0 r) →
      ContDiffOn ℝ (((k:ℕ∞ω)+1)+1) F (ball 0 r))
    (hv : ContDiffOn ℝ 1 V (ball 0 r)) :
    ContDiffOn ℝ ∞ V (ball 0 r) := by
  have h (k : ℕ) : ContDiffOn ℝ ((k:ℕ∞ω)+1) V (ball 0 r) := by
    induction k with
    | zero => simpa using hv
    | succ k ih =>
      have hf := hF k ih
      have hl : (k:ℕ∞ω)+1 ≤ ((k:ℕ∞ω)+1)+1 := le_add_of_nonneg_right (by simp)
      have hA := (hc.of_le (by simp : (k:ℕ∞ω)+1 ≤ ∞)).comp_contDiffOn ih
      have hq' := (hq.of_le (by simp : (k:ℕ∞ω)+1 ≤ ∞)).comp_contDiffOn ih
      have hV := graph_level_of_classical hp hA ih (hq'.mul (hf.of_le hl))
      have hGF := graphLevel_of_extra hf
      have hprod := ((hV.post hq).pair hGF).post (F := fun p : ℝ × ℝ => p.1*p.2)
        (contDiff_fst.mul contDiff_snd)
      rw [Nat.cast_succ]
      exact graph_classical_of_level hp (hV.post hc) hV hprod
  exact contDiffOn_infty.mpr fun k => (h k).of_le (le_add_of_nonneg_right (by simp))

end Crossing.Contact
end
