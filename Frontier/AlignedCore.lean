module

public import Frontier.AlignedDirection

@[expose] public section

/-! Paper I §10.1. Uniform convergence on compact cores of both sides
of a paired graph, at the same translation. -/
open Set Filter Metric MeasureTheory
open scoped Topology RealInnerProductSpace
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K C : Set (Model.X n)} {a : Model.X n} {ε : ℝ}
  {S : ℕ → Set (Model.X n)} {p : Model.X n → Model.X n}
  {P Y : ℕ → Model.X n → Model.X n} {Q : ℕ → Model.X n → Prop}
  {R : ℕ → Model.X n → Model.X n → Prop}

/-- Forward paired displacements converge uniformly on each compact
subset of the limiting interior. The hypotheses involve only strict
monotonicity of the limit and pairwise monotonicity on the good sets. -/
theorem DisplacementProductLimit.core_uniform
    (h : DisplacementProductLimit S Y atTop K a)
    (hv : ∀ j, 0 < volume (S j)) (hq : ∀ j, ∀ᵐ z ∂volume.restrict (S j), Q j z)
    (hp : ContinuousOn p (interior K))
    (hP : TendstoLocallyUniformlyOn P p atTop (interior K))
    (hstrict : ∀ x ∈ interior K, ∀ y ∈ interior K, x ≠ y → 0 < ⟪p x - p y, x-y⟫)
    (hm : ∀ j, ∀ x, Q j x → ∀ z, Q j z → 0 ≤ ⟪P j x - P j z, Y j x - Y j z⟫)
    (hc : IsCompact C) (hcu : C ⊆ interior K) (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ x ∈ C, Q j x → ‖Y j x - x - a‖ < ε := by
  have href : ∀ w ∈ interior K, ∃ u v : ℕ → Model.X n, Tendsto u atTop (𝓝 (p w)) ∧
      Tendsto v atTop (𝓝 (w+a)) ∧ ∀ j, ∀ x ∈ C, ∀ y,
        (Q j x ∧ y = Y j x) → 0 ≤ ⟪P j x - u j, y - v j⟫ := by
    intro w hw
    obtain ⟨z,hz,hz',hY⟩ := h.paired_sequence hw hv hq
    refine ⟨fun j => P j (z j),fun j => Y j (z j),
      core_slope_tendsto isOpen_interior hp hP hw tendsto_id hz',hY,?_⟩
    rintro j x _ _ ⟨hx,rfl⟩
    exact hm j x hx _ (hz j)
  have ht := monotone_graph_uniform (f := p) (g := fun x => x+a) (F := P)
    (R := fun j x y => Q j x ∧ y = Y j x) hc hcu
    (fun hx hk hz => core_slope_tendsto isOpen_interior hp hP hx hk hz)
    (continuous_id.add_const a).continuousOn
    (forward_ray_comparison isOpen_interior hstrict a) href hε
  filter_upwards [ht] with j hj x hx hq'
  rw [sub_sub]
  exact hj x hx (Y j x) ⟨hq',rfl⟩

/-- All inverse graph values over a translated compact core converge
uniformly to the limiting slope. No monotonicity of the limiting slope
is needed in this direction. -/
theorem DisplacementProductLimit.inverse_uniform
    (h : DisplacementProductLimit S Y atTop K a)
    (hv : ∀ j, 0 < volume (S j)) (hq : ∀ j, ∀ᵐ z ∂volume.restrict (S j), Q j z)
    (hp : ContinuousOn p (interior K))
    (hP : TendstoLocallyUniformlyOn P p atTop (interior K))
    (hm : ∀ j, ∀ z, Q j z → ∀ x ∈ C, ∀ r, R j (x+a) r → 0 ≤ ⟪x+a - Y j z, r - P j z⟫)
    (hc : IsCompact C) (hcu : C ⊆ interior K) (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ x ∈ C, ∀ r, R j (x+a) r → ‖r - p x‖ < ε := by
  refine monotone_graph_uniform (f := fun x => x+a) (F := fun _ x => x+a)
    (R := fun j x r => R j (x+a) r) hc hcu (fun _ _ hz => hz.add_const a)
    hp (fun x hx d hd b _ => inverse_ray_comparison isOpen_interior hp a x hx d hd b) ?_ hε
  intro w hw
  obtain ⟨z,hz,hz',hY⟩ := h.paired_sequence hw hv hq
  exact ⟨fun j => Y j (z j),fun j => P j (z j),hY,
    core_slope_tendsto isOpen_interior hp hP hw tendsto_id hz',
    fun j => hm j _ (hz j)⟩

theorem DisplacementProductLimit.inverse_bounded
    (h : DisplacementProductLimit S Y atTop K a)
    (hv : ∀ j, 0 < volume (S j)) (hq : ∀ j, ∀ᵐ z ∂volume.restrict (S j), Q j z)
    (hp : ContinuousOn p (interior K))
    (hP : TendstoLocallyUniformlyOn P p atTop (interior K))
    (hm : ∀ j, ∀ z, Q j z → ∀ x ∈ C, ∀ r, R j (x+a) r → 0 ≤ ⟪x+a - Y j z, r - P j z⟫)
    (hc : IsCompact C) (hcu : C ⊆ interior K) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ j in atTop, ∀ x ∈ C, ∀ r, R j (x+a) r → ‖r‖ ≤ M := by
  obtain ⟨B,hB⟩ := hc.exists_bound_of_continuousOn (hp.mono hcu)
  refine ⟨1 + |B|,by positivity,?_⟩
  filter_upwards [h.inverse_uniform hv hq hp hP hm hc hcu zero_lt_one] with j hj x hx r hr
  exact (norm_le_norm_sub_add r (p x)).trans (add_le_add (hj x hx r hr).le
    ((hB x hx).trans (le_abs_self B)))

end Crossing.Contact
end
