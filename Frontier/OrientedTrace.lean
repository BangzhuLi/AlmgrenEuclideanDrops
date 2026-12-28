import Frontier.FluxFields

/-! Traces against all possible outer unit normals. No reduced boundary or
measurable normal field is chosen. -/
open Set Filter Metric MeasureTheory LiMath.Analysis
open scoped ENNReal Topology
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {E : Set (Model.X n)}

def normalPairs (n : ℕ) : Set (Model.X n × Model.X n) := {z | ‖z.2‖ = 1}

theorem normalPairs_closed (n : ℕ) : IsClosed (normalPairs n) :=
  isClosed_eq continuous_snd.norm continuous_const

def orientedTrace (E : Set (Model.X n)) :
    ℝ × fluxFields E →ₗ[ℝ] (normalPairs n → ℝ) where
  toFun w := fun z => w.1 - inner ℝ z.val.2 (w.2.val z.val.1)
  map_add' := by
    intro a b
    funext z
    change a.1 + b.1 - inner ℝ z.val.2 (a.2.val z.val.1 + b.2.val z.val.1) =
      (a.1 - inner ℝ z.val.2 (a.2.val z.val.1)) + (b.1 - inner ℝ z.val.2 (b.2.val z.val.1))
    rw [inner_add_right]
    ring
  map_smul' := by
    intro c v
    funext z
    change c • v.1 - inner ℝ z.val.2 (c • v.2.val z.val.1) =
      c • (v.1 - inner ℝ z.val.2 (v.2.val z.val.1))
    rw [real_inner_smul_right,smul_eq_mul,smul_eq_mul,mul_sub]

theorem orientedTrace_continuous (v : ℝ × fluxFields E) :
    Continuous (orientedTrace E v) :=
  continuous_const.sub ((continuous_snd.comp continuous_subtype_val).inner
    (v.2.property.1.continuous.comp (continuous_fst.comp continuous_subtype_val)))

theorem orientedTrace_bounded (v : ℝ × fluxFields E) :
    ∃ b : ℝ, ∀ z, |orientedTrace E v z| ≤ b := by
  obtain ⟨B,hB⟩ := v.2.property.2.1
  refine ⟨|v.1| + B,fun z => ?_⟩
  change |v.1 - inner ℝ z.val.2 (v.2.val z.val.1)| ≤ _
  refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [show ‖z.val.2‖ = 1 from z.property,one_mul]
  exact hB _

theorem orientedTrace_pos (hn : 1 ≤ n) (he : Model.finitePerimeter E)
    (hv : volume E ≠ ⊤) (w : ℝ × fluxFields E)
    (h : ∀ z, 0 < orientedTrace E w z) : 0 ≤ signedDiv E w := by
  let V := w.2.val
  have hl (y ν : Model.X n) (hν : ‖ν‖ = 1) : inner ℝ ν (V y) < w.1 :=
    sub_pos.mp (h ⟨(y,ν),hν⟩)
  let e : Model.X n := PiLp.single 2 (⟨0,hn⟩ : Fin n) (1 : ℝ)
  have he₁ : ‖e‖ = 1 := by unfold e; rw [PiLp.norm_single,norm_one]
  have hp : 0 < w.1 := by
    have h₁ := hl 0 e he₁
    have h₂ := hl 0 (-e) (by rw [norm_neg,he₁])
    rw [inner_neg_left] at h₂
    linarith
  have hb (y) : ‖V y‖ ≤ w.1 := by
    by_cases hy : V y = 0
    · rw [hy,norm_zero]
      exact hp.le
    have h₀ := norm_pos_iff.mpr hy
    have hν : ‖‖V y‖⁻¹ • V y‖ = 1 := by
      rw [norm_smul_of_nonneg (inv_pos.mpr h₀).le,inv_mul_cancel₀ h₀.ne']
    have hu := hl y _ hν
    rw [real_inner_smul_left,real_inner_self_eq_norm_sq,sq,← mul_assoc,
      inv_mul_cancel₀ h₀.ne',one_mul] at hu
    exact hu.le
  exact sub_nonneg.mpr (integral_traceDiv_finite hn he hv w.2.property.1
    w.2.property.2.2 hp hb)

end Crossing.Contact
end
