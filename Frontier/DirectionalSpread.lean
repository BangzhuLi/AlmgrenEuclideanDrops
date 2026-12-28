import Frontier.GapPerimeter
import Frontier.ShearMoment
import Frontier.SmoothGradient

/-! Coercivity of the positive directional averages of a balanced gradient.
The direction is arbitrary, with no dimension-dependent coordinate choices. -/
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K : Set (Model.X n)} {g : Model.X n → ℝ} {m : ℝ}

theorem uniform_direction_abs (hk : Model.body K) (hg : Model.uniform g m)
    {u : Model.X n} (hu : u ≠ 0) :
    0 < ∫ x in K, |inner ℝ (gradient g x) u| := by
  have hs : ContDiff ℝ 1 (gradient g) := smooth_gradient_C1 (hg.2.1.of_le (by simp))
  let f := fun x => inner ℝ (gradient g x) u
  have hf : Continuous f := hs.continuous.inner continuous_const
  by_contra! hb
  have hnn : ∀ x, 0 ≤ |f x| := fun _ => abs_nonneg _
  have he := (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall hnn)
    (hf.abs.continuousOn.integrableOn_compact hk.1)).mp
      (le_antisymm hb (integral_nonneg hnn))
  obtain ⟨x,hx⟩ := hk.2.2
  have hz : f =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [isOpen_interior.mem_nhds hx] with z hz
    have hsub : K ⊆ closure (interior K) := by
      rw [hk.2.1.closure_interior_eq_closure_of_nonempty_interior hk.2.2]
      exact subset_closure
    exact abs_eq_zero.mp (Measure.eqOn_of_ae_eq he hf.abs.continuousOn
      continuousOn_const hsub (interior_subset hz))
  have hj := fderiv_inner_apply ℝ (hs.differentiable (by norm_num) x)
    (differentiableAt_const (c := u)) u
  rw [hz.fderiv_eq] at hj
  simp at hj
  exact (mul_pos hg.1 (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hu))).not_ge
    ((hg.2.2 x u).trans_eq hj.symm)

theorem uniform_direction_spread (hk : Model.body K) (hg : Model.uniform g m) :
    ∃ a : ℝ, 0 < a ∧ ∀ u : Model.X n, a * ‖u‖ ≤
      ∫ x in K, |inner ℝ (gradient g x) u| := by
  let F := fun u => ∫ x in K, |inner ℝ (gradient g x) u|
  have hs : ContDiff ℝ 1 (gradient g) := smooth_gradient_C1 (hg.2.1.of_le (by simp))
  have hcont : Continuous F := continuous_parametric_integral_of_continuous
    (f := fun u x => |inner ℝ (gradient g x) u|)
    (((hs.continuous.comp continuous_snd).inner continuous_fst).abs) hk.1
  by_cases h : (sphere (0 : Model.X n) 1).Nonempty
  · obtain ⟨e,he,hmin⟩ := (isCompact_sphere (0 : Model.X n) 1).exists_isMinOn h hcont.continuousOn
    have hne : e ≠ 0 := by
      intro hz
      simp [hz] at he
    refine ⟨F e,uniform_direction_abs hk hg hne,?_⟩
    intro u
    by_cases hu : u = 0
    · simp [hu]
    have hm := hmin (show ‖u‖⁻¹ • u ∈ sphere (0 : Model.X n) 1 from by
      rw [mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_inv,
        abs_norm,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu)])
    change F e ≤ ∫ x in K, |inner ℝ (gradient g x) (‖u‖⁻¹ • u)| at hm
    simp only [real_inner_smul_right,abs_mul,abs_inv,abs_norm,integral_const_mul] at hm
    rwa [le_inv_mul_iff₀ (norm_pos_iff.mpr hu),mul_comm] at hm
  refine ⟨1,one_pos,?_⟩
  intro u
  by_cases hu : u = 0
  · simp [hu]
  exact (h ⟨‖u‖⁻¹ • u,by rw [mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,
    abs_inv,abs_norm,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu)]⟩).elim

end Crossing.Contact
end
