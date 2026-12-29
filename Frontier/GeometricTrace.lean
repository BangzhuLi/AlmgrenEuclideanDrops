module

public import Frontier.GeometricNormal
public import Frontier.RayArc

@[expose] public section

open Set Filter
open scoped ContDiff Topology
noncomputable section
namespace Crossing.Contact

variable {n : ℕ} {K : Set (Model.X n)} {g φ : Model.X n → ℝ}
  {y v : Model.X n} {a : ℝ} {V : Model.X n → Model.X n}

/-- A local defining function with gradient equal to the prescribed
supporting unit normal at the base point. -/
theorem geometric_level (h : StationaryGeometry g K a)
    (ho : ∀ y v, Outer K y v → V y = v) (hy : Outer K y v) :
    ∃ F : Model.X n → ℝ, ContDiffAt ℝ 2 F y ∧ F y = 0 ∧ HasGradientAt F v y ∧
      ∀ᶠ p in 𝓝 y, F p = 0 → Outer K p (V p) := by
  obtain ⟨U,φ,hu,hyU,hφ,hz,hr,_⟩ := h.2 y (outer_on_frontier hy)
  have h₂ : ContDiffAt ℝ 2 φ y := (hφ.contDiffAt (hu.mem_nhds hyU)).of_le (by norm_num)
  have he := (level_patch h.1 hu hφ hr hyU).2.1 v hy
  let c := ‖gradient φ y‖⁻¹
  have hc : c ≠ 0 := inv_ne_zero (norm_ne_zero_iff.mpr (hr y hyU).2)
  refine ⟨fun p => c • φ p, h₂.const_smul c, by simp only [hz,smul_zero], ?_, ?_⟩
  · rw [← he, Model.normal, hasGradientAt_iff_hasFDerivAt, map_smul]
    exact (h₂.differentiableAt (by decide)).hasGradientAt.hasFDerivAt.const_smul c
  · filter_upwards [hu.mem_nhds hyU] with p hp
    intro hzero
    have hpz : φ p = 0 := (smul_eq_zero.mp hzero).resolve_left hc
    have hout := (level_patch h.1 hu hφ hr hp).2.2 hpz
    rwa [ho _ _ hout]

/-- Every tangent direction occurs as the velocity of a two-sided
boundary arc for any extension of the supporting normal. -/
theorem geometric_arc (h : StationaryGeometry g K a)
    (ho : ∀ y v, Outer K y v → V y = v) (hy : Outer K y v) :
    ∀ w, inner ℝ v w = 0 → Arc K V y w := by
  obtain ⟨F,hF,hz,hg,hl⟩ := geometric_level h ho hy
  have he := ho _ _ hy
  have ht : inner ℝ (V y) ((y-v)-y) < 0 := by
    rw [sub_right_comm, sub_self, zero_sub, inner_neg_right, he, real_inner_self_eq_norm_sq,
      hy.2.1]
    norm_num
  rw [← he] at hg
  exact fun _ hw => arc_of_ray (ray_chart_of_level hF hz hg hl ht) ht (by rwa [he])

/-- The projected derivative is independent of the chosen ambient
extension. The trace and positivity are consequently inherited from
the local level normal in the stationary equation. -/
theorem geometric_trace (h : StationaryGeometry g K a) (hV : ContDiff ℝ 2 V)
    (ho : ∀ y v, Outer K y v → V y = v) (hy : Outer K y v) :
    LinearMap.trace ℝ (Model.X n) ((fderiv ℝ V y).toLinearMap * P v) = a - g y ∧
    ∀ w : Model.X n, w ≠ 0 → inner ℝ v w = 0 →
      0 < inner ℝ (fderiv ℝ V y w) w := by
  obtain ⟨U,φ,hu,hyU,hφ,_,hr,hpos,htr⟩ := h.2 y (outer_on_frontier hy)
  have h₂ : ContDiffAt ℝ 2 φ y := (hφ.contDiffAt (hu.mem_nhds hyU)).of_le (by norm_num)
  have hne := (hr y hyU).2
  have he := (level_patch h.1 hu hφ hr hyU).2.1 v hy
  have heq : V =ᶠ[𝓝[skin K] y] Model.normal φ := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hu.mem_nhds hyU), self_mem_nhdsWithin]
      with p hp hp'
    obtain ⟨m,hm⟩ := hp'
    exact (ho _ _ hm).trans ((level_patch h.1 hu hφ hr hp).2.1 m hm).symm
  have hD : HasFDerivWithinAt V (fderiv ℝ (Model.normal φ) y) (skin K) y :=
    (normalized_level_regular h₂ hne).1.hasFDerivAt.hasFDerivWithinAt.congr_of_eventuallyEq
      heq ((ho _ _ hy).trans he.symm)
  have hproj := projected_derivative_unique hy.2.1 (N := V) (N' := V) (fun _ _ => rfl)
    (hV.differentiable (by decide) y).hasFDerivAt.hasFDerivWithinAt hD (geometric_arc h ho hy)
  constructor
  · rw [hproj, ← he, trace_normal_eq_divField h₂ hne]
    exact eq_sub_of_add_eq htr
  · intro w hw ht
    have hw' : fderiv ℝ V y w = fderiv ℝ (Model.normal φ) y w := by
      have he' := DFunLike.congr_fun hproj w
      simpa only [Module.End.mul_apply, P_apply, ht, zero_smul, sub_zero] using! he'
    rw [hw']
    exact hpos w hw (by rwa [he])

end Crossing.Contact
end
