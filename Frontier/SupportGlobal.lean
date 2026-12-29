module

public import Frontier.SupportMidpoint
public import Mathlib.Topology.Order.Compact

@[expose] public section
open Set
noncomputable section
namespace Crossing.Contact
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {h : E → ℝ} {c δ : ℝ}

/-- A strict convex perturbation rules out an interior excess over the
chord, requiring midpoint estimates only at arbitrarily small scales. -/
private theorem midpoint_chord {f : ℝ → ℝ} (hf : Continuous f)
    (hlocal : ∀ t : ℝ, ∀ ε : ℝ, 0 < ε → ∃ s : ℝ, 0 < s ∧ s < ε ∧
      2 * f t ≤ f (t+s) + f (t-s)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    f t ≤ (1 - t) * f 0 + t * f 1 := by
  by_contra! h
  let k := f t - ((1 - t) * f 0 + t * f 1)
  have hk : 0 < k := sub_pos.mpr h
  let F : ℝ → ℝ := fun s => f s - ((1-s) * f 0 + s * f 1) + (k/2)*s^2
  have hF : Continuous F := by unfold F; fun_prop
  obtain ⟨x,hx,hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨t,ht⟩ hF.continuousOn
  have hxt : k/2 < F x := by
    apply lt_of_lt_of_le _ (hmax ht)
    change k/2 < k + (k/2)*t^2
    exact lt_of_lt_of_le (half_lt_self hk) (le_add_of_nonneg_right (by positivity))
  have hzero : 0 < x := lt_of_le_of_ne hx.1 (by
    rintro rfl
    simp [F] at hxt
    linarith)
  have hone : x < 1 := lt_of_le_of_ne hx.2 (by
    rintro rfl
    simp [F] at hxt)
  obtain ⟨s,hs,hb,hl⟩ := hlocal x (min x (1-x)) (lt_min hzero (sub_pos.mpr hone))
  obtain ⟨hb₁,hb₂⟩ := lt_min_iff.mp hb
  have hp : F (x+s) ≤ F x := hmax (show x+s ∈ Icc (0 : ℝ) 1 from ⟨by linarith,by linarith⟩)
  have hm : F (x-s) ≤ F x := hmax (show x-s ∈ Icc (0 : ℝ) 1 from ⟨by linarith,by linarith⟩)
  unfold F at hp hm
  linarith only [hl, hp, hm, mul_pos hk (sq_pos_of_pos hs)]

/-- Local midpoint inequalities suffice for continuous functions on the whole
space. The size of the neighbourhood may vary from point to point. -/
theorem convexOn_univ_of_local_midpoint {f : E → ℝ} (hf : Continuous f)
    (hlocal : ∀ x : E, ∃ ρ : ℝ, 0 < ρ ∧ ∀ z : E, ‖z‖ < ρ →
      2 * f x ≤ f (x+z) + f (x-z)) :
    ConvexOn ℝ univ f := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  let p : ℝ → E := fun t => (1-t) • x + t • y
  have hp : Continuous p := by unfold p; fun_prop
  have h : f (p b) ≤ (1-b) * f (p 0) + b * f (p 1) := by
    refine midpoint_chord (hf.comp hp) ?_ ⟨hb,by linarith⟩
    intro t ε hε
    obtain ⟨ρ,hρ,hm⟩ := hlocal (p t)
    obtain ⟨s,hs,hb'⟩ := exists_between (lt_min hε
      (show 0 < ρ / (‖y-x‖ + 1) by positivity))
    have hs' := (lt_div_iff₀ (by positivity)).mp (lt_min_iff.mp hb').2
    have hn : ‖s • (y-x)‖ < ρ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs]
      linarith only [hs',hs]
    refine ⟨s,hs,(lt_min_iff.mp hb').1,?_⟩
    change 2 * f (p t) ≤ f (p (t+s)) + f (p (t-s))
    rw [show p (t+s) = p t + s • (y-x) by unfold p; module,
        show p (t-s) = p t - s • (y-x) by unfold p; module]
    exact hm _ hn
  simp [p, show 1-b = a by linarith] at h
  exact h

/-- A uniform lower second difference in tangential directions gives a
convex norm-corrected support function globally. The width assumption
handles segments through zero, including the one-dimensional case. -/
theorem support_sub_norm_convexOn (hc : 0 < c) (hd : 0 < δ)
    (hom : ∀ (r : ℝ), 0 < r → ∀ v : E, h (r • v) = r * h v)
    (hcv : ConvexOn ℝ univ h)
    (hmid : ∀ u e : E, ‖u‖ = 1 → ‖e‖ = 1 → inner ℝ u e = 0 →
      ∀ s : ℝ, 0 < s → s < δ → c * s^2 ≤ h (u+s•e) + h (u-s•e) - 2*h u)
    (hcont : Continuous h) (hwidth : ∀ x : E, c/4 * ‖x‖ ≤ h x + h (-x)) :
    ConvexOn ℝ univ (fun x => h x - c/8 * ‖x‖) := by
  let F : E → ℝ := fun x => h x - c/8 * ‖x‖
  have hhom : ∀ (r : ℝ), 0 < r → ∀ v : E, F (r • v) = r * F v := by
    intro r hr v
    unfold F
    rw [hom r hr, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    ring
  change ConvexOn ℝ univ F
  apply convexOn_univ_of_local_midpoint (by unfold F; fun_prop)
  intro x
  by_cases hx : x = 0
  · refine ⟨1,one_pos,?_⟩
    intro z _
    have h₀ := hom 2 (by norm_num) 0
    rw [smul_zero] at h₀
    unfold F
    rw [hx, zero_add, zero_sub, norm_neg, norm_zero]
    linarith only [hwidth z,h₀]
  have hx' := norm_pos_iff.mpr hx
  have hδ : 0 < min (1/2) δ := lt_min (by norm_num) hd
  refine ⟨‖x‖ * min (1/2) δ, mul_pos hx' hδ, ?_⟩
  intro z hz
  have hu : ‖‖x‖⁻¹ • x‖ = 1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hx'),inv_mul_cancel₀ hx'.ne']
  have hsmall : ‖‖x‖⁻¹ • z‖ < min (1/2) δ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hx')]
    exact (inv_mul_lt_iff₀ hx').mpr hz
  have hm : 2 * F (‖x‖⁻¹ • x) ≤ F (‖x‖⁻¹ • x + ‖x‖⁻¹ • z) +
      F (‖x‖⁻¹ • x - ‖x‖⁻¹ • z) :=
    support_midpoint_unit hc hd hom hcv hmid _ _ hu hsmall
  rw [← smul_add,← smul_sub,hhom _ (inv_pos.mpr hx'),hhom _ (inv_pos.mpr hx'),
      hhom _ (inv_pos.mpr hx')] at hm
  apply (mul_le_mul_iff_right₀ (inv_pos.mpr hx')).mp
  linarith only [hm]

end Crossing.Contact
end
