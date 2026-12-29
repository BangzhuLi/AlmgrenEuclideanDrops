module

public import Frontier.SupportFrontier
public import Frontier.NormalTrace

@[expose] public section

open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
noncomputable section
namespace Crossing.Contact
open LiMath.Analysis
variable {n : ℕ} {K : Set (Model.X n)} {φ g : Model.X n → ℝ}
  {x v : Model.X n} {a : ℝ}

/-- The original local geometric hypotheses, before deriving finite perimeter. -/
def StationaryGeometry (g : Model.X n → ℝ) (K : Set (Model.X n)) (a : ℝ) : Prop :=
  Model.body K ∧ ∀ x ∈ frontier K, ∃ V : Set (Model.X n), ∃ φ : Model.X n → ℝ,
    IsOpen V ∧ x ∈ V ∧ ContDiffOn ℝ ∞ φ V ∧ φ x = 0 ∧
    (∀ y ∈ V, (y ∈ K ↔ φ y ≤ 0) ∧ gradient φ y ≠ 0) ∧
    (∀ w : Model.X n, w ≠ 0 → inner ℝ (Model.normal φ x) w = 0 →
      0 < inner ℝ (fderiv ℝ (Model.normal φ) x w) w) ∧
    Model.divField (Model.normal φ) x + g x = a

theorem stationary_geometry (h : Model.stationary g K a) : StationaryGeometry g K a :=
  ⟨h.1,h.2.2⟩

theorem level_normal_C2 (h : ContDiffAt ℝ 3 φ x) (hne : gradient φ x ≠ 0) :
    ContDiffAt ℝ 2 (Model.normal φ) x := by
  have hd : ContDiffAt ℝ 2 (fderiv ℝ φ) x := h.fderiv_right (by decide)
  have hg : ContDiffAt ℝ 2 (gradient φ) x :=
    (InnerProductSpace.toDual ℝ (Model.X n)).symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp x hd
  exact ((hg.norm ℝ hne).inv (norm_ne_zero_iff.mpr hne)).smul hg

/-- A regular level for a local defining function cuts out exactly the frontier. -/
theorem level_iff_frontier (hcl : IsClosed K) (hφ : ContinuousAt φ x)
    (hne : gradient φ x ≠ 0) (hl : ∀ᶠ y in 𝓝 x, y ∈ K ↔ φ y ≤ 0) :
    φ x = 0 ↔ x ∈ frontier K := by
  constructor
  · intro hz
    refine ⟨subset_closure (hl.self_of_nhds.mpr hz.le), fun hi => ?_⟩
    have hmax : IsLocalMax φ x := by
      filter_upwards [hl,mem_interior_iff_mem_nhds.mp hi] with y hy hyK
      exact (hy.mp hyK).trans hz.ge
    exact hne (by simp only [gradient, hmax.fderiv_eq_zero, map_zero])
  · intro hx
    refine le_antisymm (hl.self_of_nhds.mp (hcl.frontier_subset hx)) ?_
    by_contra! h
    apply hx.2
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [hl,hφ.eventually (Iio_mem_nhds h)] with y hy hlt
    exact hy.mpr (le_of_lt hlt)

/-- Every supporting unit vector agrees with the normalized gradient.
The difference of two distinct unit vectors would enter the sublevel
set strictly while pointing strictly outside the supporting half-space. -/
theorem level_outer_unique (ho : Outer K x v) (hφ : ContDiffAt ℝ 2 φ x)
    (hz : φ x = 0) (hne : gradient φ x ≠ 0)
    (hl : ∀ᶠ y in 𝓝 x, y ∈ K ↔ φ y ≤ 0) : Model.normal φ x = v := by
  let u := Model.normal φ x
  have hu : ‖u‖ = 1 := (normalized_level_regular hφ hne).2.self_of_nhds
  by_contra h
  have hd : 0 < ‖u-v‖^2 := pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr h)) _
  rw [norm_sub_sq_real,hu,ho.2.1] at hd
  have hi : inner ℝ u (v-u) < 0 := by
    rw [inner_sub_right,real_inner_self_eq_norm_sq,hu]
    linarith
  have he : 0 < inner ℝ v (v-u) := by
    rw [inner_sub_right,real_inner_self_eq_norm_sq,ho.2.1,real_inner_comm u v]
    linarith
  have hneg : inner ℝ (gradient φ x) (v-u) < 0 := by
    unfold u Model.normal at hi
    rw [real_inner_smul_left] at hi
    exact neg_of_mul_neg_right hi (inv_nonneg.mpr (norm_nonneg _))
  let p := fun t : ℝ => x + t • (v-u)
  have hp : p 0 = x := by simp [p]
  have hpd : HasDerivAt p (v-u) 0 := by
    simpa only [one_smul] using (((hasDerivAt_id' (0:ℝ)).smul_const (v-u)).const_add x)
  have hder : HasDerivAt (φ ∘ p) (inner ℝ (gradient φ x) (v-u)) 0 :=
    ((hφ.differentiableAt (by decide)).hasGradientAt.hasFDerivAt).comp_hasDerivAt_of_eq
      0 hpd hp.symm
  have ht : ∀ᶠ t in 𝓝[>] (0:ℝ), t⁻¹ * φ (p t) < 0 := by
    simpa only [smul_eq_mul, Function.comp_apply, zero_add, hp, hz, sub_zero, mem_Iio] using
      hder.tendsto_slope_zero_right.eventually (Iio_mem_nhds hneg)
  have hloc : ∀ᶠ t in 𝓝 (0:ℝ), p t ∈ K ↔ φ (p t) ≤ 0 :=
    hpd.continuousAt.eventually (by rwa [hp])
  have hpos : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t,htn,htp,hk⟩ := (ht.and (hpos.and
    (hloc.filter_mono nhdsWithin_le_nhds))).exists
  have ht0 : 0 < t := htp
  have hs := ho.2.2 _ (hk.mpr (neg_of_mul_neg_right htn (by positivity)).le)
  unfold p at hs
  rw [add_sub_cancel_left,real_inner_smul_right] at hs
  exact (mul_pos ht0 he).not_ge hs

/-- Local normal representatives are unique throughout their common patch. -/
theorem level_patch (hK : Model.body K) {V : Set (Model.X n)} (hV : IsOpen V)
    (hφ : ContDiffOn ℝ ∞ φ V) (hl : ∀ y ∈ V, (y ∈ K ↔ φ y ≤ 0) ∧ gradient φ y ≠ 0)
    (hx : x ∈ V) :
    (φ x = 0 ↔ x ∈ frontier K) ∧
    (∀ v, Outer K x v → Model.normal φ x = v) ∧
    (φ x = 0 → Outer K x (Model.normal φ x)) := by
  have ht := hφ.contDiffAt (hV.mem_nhds hx)
  have hm : ∀ᶠ y in 𝓝 x, y ∈ K ↔ φ y ≤ 0 :=
    (hV.eventually_mem hx).mono fun y hy => (hl y hy).1
  have hf := level_iff_frontier hK.1.isClosed ht.continuousAt (hl x hx).2 hm
  have hu : ∀ v, Outer K x v → Model.normal φ x = v := fun v hv =>
    level_outer_unique hv (ht.of_le (by norm_num)) (hf.mpr (outer_on_frontier hv)) (hl x hx).2 hm
  refine ⟨hf,hu,fun hz => ?_⟩
  obtain ⟨v,hv⟩ := frontier_outer hK.1.isClosed hK.2.1 hK.2.2 (hf.mp hz)
  rwa [hu v hv]

end Crossing.Contact
end
