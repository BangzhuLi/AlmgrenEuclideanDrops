module

public import Frontier.HullRate

@[expose] public section

/-! Uniform divergence estimates for products of a fixed vector field
with a bounded equi-Lipschitz family on a compact neighbourhood. -/
open Set Filter MeasureTheory Metric LiMath.Analysis
open scoped Topology ContDiff NNReal ENNReal
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K : Set (Model.X n)} {p q u x y : Model.X n} {r t a b : ℝ}

variable {D A B : Set (Model.X n)} {d ψ f : Model.X n → ℝ} {W V : Model.X n → Model.X n}
variable {σ : Measure (Model.X n)} {c : ℝ}
open scoped Pointwise

theorem compact_trace_smul_bound (hD : IsCompact D) (hV : LocallyLipschitz V)
    (B : ℝ≥0) :
    ∃ J : ℝ, 0 ≤ J ∧ ∀ (f : Model.X n → ℝ), LipschitzOnWith B f D →
      (∀ x ∈ D, |f x| ≤ B) →
      ∀ x ∈ interior D, |traceDiv (fun y => f y • V y) x| ≤ J := by
  obtain ⟨L,hL⟩ := hV.locallyLipschitzOn.exists_lipschitzOnWith_of_compact hD
  obtain ⟨R,hR⟩ := hD.exists_bound_of_continuousOn hV.continuous.continuousOn
  let P := B*L + B*(|R|).toNNReal
  let T : (Model.X n →L[ℝ] Model.X n) →ₗ[ℝ] ℝ :=
    { toFun := fun A => LinearMap.trace ℝ (Model.X n) A.toLinearMap
      map_add' := fun a b => by simp
      map_smul' := fun a b => by simp }
  obtain ⟨J,hJ⟩ := (isCompact_closedBall (0 : Model.X n →L[ℝ] Model.X n) (P:ℝ)
    ).exists_bound_of_continuousOn T.continuous_of_finiteDimensional.continuousOn
  refine ⟨|J|,abs_nonneg _,?_⟩
  intro f hf hb x hx
  have hprod : LipschitzOnWith P (fun y => f y • V y) D := by
    rw [lipschitzOnWith_iff_norm_sub_le] at hL hf ⊢
    intro y hy z hz
    have H := norm_sub_le_norm_sub_add_norm_sub (f y • V y) (f y • V z) (f z • V z)
    refine H.trans ?_
    rw [← smul_sub,← sub_smul,norm_smul,norm_smul,Real.norm_eq_abs (f y)]
    refine (add_le_add (mul_le_mul (hb y hy) (hL hy hz) (norm_nonneg _)
      B.coe_nonneg) (mul_le_mul (hf hy hz) ((hR z hz).trans (le_abs_self _))
        (norm_nonneg _) (mul_nonneg B.coe_nonneg (norm_nonneg _)))).trans_eq ?_
    simp only [P,NNReal.coe_add,NNReal.coe_mul,Real.coe_toNNReal _ (abs_nonneg R)]
    ring
  have hder := norm_fderiv_le_of_lipschitzOn ℝ (mem_interior_iff_mem_nhds.mp hx) hprod
  have hm : fderiv ℝ (fun y => f y • V y) x ∈
      closedBall (0 : Model.X n →L[ℝ] Model.X n) (P:ℝ) := by
    rw [mem_closedBall,dist_zero_right]
    exact hder
  exact (show |traceDiv (fun y => f y • V y) x| ≤ J by
    rw [← Real.norm_eq_abs]; exact hJ _ hm).trans (le_abs_self _)

theorem norm_extension_collar (hn : 1 ≤ n) (hk : Model.body K)
    (hr : 0 < r) (hs : InnerSpheres K r) :
    ∃ (L : ℝ≥0) (V : Model.X n → Model.X n), LipschitzWith L V ∧
      ∀ x, -(r/2) < signedSupport K x → V x = gradient (signedSupport K) x := by
  have hl := (signed_collar hn hk hr hs).2.2
  have hlip : LipschitzOnWith (Real.toNNReal (2/r)) (gradient (signedSupport K))
      {x | -(r/2) < signedSupport K x} := by
    rw [lipschitzOnWith_iff_norm_sub_le,Real.coe_toNNReal _ (by positivity)]
    exact hl
  obtain ⟨U,hU,he⟩ := hlip.extend_finite_dimension
  exact ⟨_,U,hU,fun x hx => (he (show x ∈ {x | -(r/2) < signedSupport K x} from hx)).symm⟩

theorem compact_collar (hD : IsCompact D) :
    ∃ E : Set (Model.X n), IsCompact E ∧ D ⊆ interior E := by
  refine ⟨D + closedBall 0 1,hD.add (isCompact_closedBall _ _),?_⟩
  intro x hx
  apply mem_interior_iff_mem_nhds.mpr
  refine mem_of_superset (closedBall_mem_nhds x zero_lt_one) ?_
  intro y hy
  refine ⟨x,hx,y-x,?_,by abel_nf⟩
  rw [mem_closedBall,dist_zero_right,← dist_eq_norm]
  exact hy

end Crossing.Contact
end
