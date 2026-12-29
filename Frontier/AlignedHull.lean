module

public import Frontier.AlignedTransport

@[expose] public section

/-! Interior inclusion from dense limiting pairs by separation. This avoids
perturbing simplices. Preliminary translations may depend on the index. -/
open Set Filter Metric MeasureTheory
open scoped Topology RealInnerProductSpace NNReal
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian
variable {n : ℕ} {K C : Set (Model.X n)} {a : Model.X n}
  {S E D : ℕ → Set (Model.X n)} {b : ℕ → Model.X n}
  {Y : ℕ → Model.X n → Model.X n}

/-- If a convex set has interior, tests against all unit vectors
detect membership in the interior, even without closedness. -/
private theorem interior_of_no_unit_separator {A : Set (Model.X n)} (hc : Convex ℝ A)
    (hi : (interior A).Nonempty) {x : Model.X n}
    (h : ∀ d, (∀ y ∈ A, 0 ≤ ⟪x-y,d⟫) → ‖d - (0 : Model.X n)‖ < 1) :
    x ∈ interior A := by
  by_contra hh
  obtain ⟨L,hL⟩ := geometric_hahn_banach_open_point hc.interior isOpen_interior hh
  have hbd : A ⊆ {y | L y ≤ L x} := by
    have hs : interior A ⊆ {y | L y ≤ L x} := fun y hy => (hL y hy).le
    have h' := closure_minimal hs (isClosed_le L.continuous continuous_const)
    rw [hc.closure_interior_eq_closure_of_nonempty_interior hi] at h'
    exact subset_closure.trans h'
  let v := (InnerProductSpace.toDual ℝ (Model.X n)).symm L
  have hv (z : Model.X n) : ⟪v,z⟫ = L z := by
    unfold v
    rw [InnerProductSpace.toDual_symm_apply]
  have hn : v ≠ 0 := by
    intro hz
    obtain ⟨y,hy⟩ := hi
    have ht := hL y hy
    rw [← hv,← hv,hz,inner_zero_left,inner_zero_left] at ht
    exact lt_irrefl _ ht
  have ht := h (‖v‖⁻¹ • v) (fun y hy => by
    rw [real_inner_comm,real_inner_smul_left,hv,map_sub]
    exact mul_nonneg (by positivity) (sub_nonneg.mpr (hbd hy)))
  rw [sub_zero,norm_smul,Real.norm_of_nonneg (by positivity),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hn)] at ht
  exact lt_irrefl _ ht

/-- Pointwise approximation along a common sequence suffices for eventual
inclusion of every compact core in the interior of moving convex sets. -/
theorem convex_core_eventually_inside
    (hd : ∀ j, Convex ℝ (D j)) (hi : ∀ j, (interior (D j)).Nonempty)
    (ha : ∀ w ∈ interior K, ∃ z : ℕ → Model.X n,
      Tendsto z atTop (𝓝 (w+a)) ∧ ∀ j, z j + b j ∈ D j)
    (hc : IsCompact C) (hcu : C ⊆ interior K) :
    ∀ᶠ j in atTop, ∀ x ∈ C, x + a + b j ∈ interior (D j) := by
  let R := fun j (x d : Model.X n) => ∀ y ∈ D j, 0 ≤ ⟪x+a+b j-y,d⟫
  have href : ∀ w ∈ interior K, ∃ u v : ℕ → Model.X n, Tendsto u atTop (𝓝 (w+a)) ∧
      Tendsto v atTop (𝓝 0) ∧ ∀ j, ∀ x ∈ C, ∀ d, R j x d → 0 ≤ ⟪x+a - u j,d - v j⟫ := by
    intro w hw
    obtain ⟨z,hz,hz'⟩ := ha w hw
    refine ⟨z,fun _ => 0,hz,tendsto_const_nhds,?_⟩
    intro j x _ d h
    simpa only [sub_zero,add_sub_add_right_eq_sub] using h _ (hz' j)
  have ht := monotone_graph_uniform (f := fun x => x+a) (F := fun _ x => x+a)
    (g := fun _ => 0) (R := R) hc hcu (fun _ _ hz => hz.add_const a)
    continuousOn_const (fun x hx d h b _ =>
      inverse_ray_comparison isOpen_interior continuousOn_const a x hx d h b)
    href zero_lt_one
  filter_upwards [ht] with j hj x hx
  exact interior_of_no_unit_separator (hd j) (hi j) (hj x hx)

/-- The source cores eventually lie in the moving interiors. -/
theorem DisplacementProductLimit.source_core
    (h : DisplacementProductLimit S Y atTop K a)
    (hs : ∀ j, Model.body (S j)) (hc : IsCompact C) (hcu : C ⊆ interior K) :
    ∀ᶠ j in atTop, C ⊆ interior (S j) := by
  have hv (j : ℕ) := Measure.measure_pos_of_nonempty_interior volume (hs j).2.2
  have hq (j : ℕ) : ∀ᵐ z ∂volume.restrict (S j), z ∈ S j :=
    ae_restrict_mem (hs j).1.measurableSet
  have ha : ∀ w ∈ interior K, ∃ z : ℕ → Model.X n,
      Tendsto z atTop (𝓝 (w+0)) ∧ ∀ j, z j + 0 ∈ S j := by
    intro w hw
    obtain ⟨v,hv',hvx,_⟩ := h.paired_sequence hw hv hq
    exact ⟨v,by simpa using hvx,by simpa using hv'⟩
  have hh := convex_core_eventually_inside (b := fun _ => 0) (a := 0)
    (fun j => (hs j).2.1) (fun j => (hs j).2.2) ha hc hcu
  filter_upwards [hh] with j hj x hx
  simpa only [add_zero] using hj x hx

/-- The actual targets may be unbounded; positive restricted mass of
the moving support is enough. The translations are not assumed bounded. -/
theorem aligned_support_hull_core
    (h : DisplacementProductLimit S (fun j x => Y j x - b j) atTop K a)
    (hv : ∀ j, 0 < volume (S j))
    (hm : ∀ j, AEMeasurable (Y j) (volume.restrict (S j)))
    (hp : ∀ j, (volume.restrict (S j)).map (Y j) = volume.restrict (E j))
    (hc : IsCompact C) (hcu : C ⊆ interior K) :
    ∀ᶠ j in atTop, ∀ x ∈ C, x + a + b j ∈
      interior (convexHull ℝ (volume.restrict (E j)).support) := by
  let D := fun j => convexHull ℝ (volume.restrict (E j)).support
  have hD (j : ℕ) : Convex ℝ (D j) := convex_convexHull _ _
  have hq (j : ℕ) : ∀ᵐ z ∂volume.restrict (S j), Y j z ∈ D j := by
    apply ae_of_ae_map (hm j)
    rw [hp j]
    have hh : ∀ᵐ y ∂volume.restrict (E j), y ∈ (volume.restrict (E j)).support :=
      Measure.support_mem_ae
    exact hh.mono (fun _ hy => subset_convexHull ℝ _ hy)
  have hi (j : ℕ) : (interior (D j)).Nonempty := by
    have : NeZero (volume.restrict (S j)) :=
      ⟨fun h' => (hv j).ne' (Measure.restrict_eq_zero.mp h')⟩
    have hn : ∀ᵐ z ∂volume.restrict (S j), Y j z ∉ frontier (D j) := by
      have hh : ∀ᵐ y ∂(volume.restrict (S j)).map (Y j), y ∉ frontier (D j) := by
        rw [hp j]
        exact ae_restrict_of_ae (ae_iff.mpr (by simpa using (hD j).addHaar_frontier volume))
      exact ae_of_ae_map (hm j) hh
    obtain ⟨z,hz,hz'⟩ := ((hq j).and hn).exists
    exact ⟨Y j z,Classical.byContradiction fun h' => hz' ⟨subset_closure hz,h'⟩⟩
  refine convex_core_eventually_inside hD hi ?_ hc hcu
  intro w hw
  obtain ⟨v,hv',_,hvy⟩ := h.paired_sequence hw hv hq
  exact ⟨fun j => Y j (v j) - b j,hvy,fun j => by simpa using hv' j⟩

end Crossing.Contact
end
