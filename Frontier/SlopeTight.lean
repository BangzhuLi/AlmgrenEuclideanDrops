module

public import Frontier.Envelope
public import Frontier.Coordinates
public import Frontier.MassRepair

@[expose] public section

/-! Uniform volume tails of the regularized roof slopes.
An inner homothety yields a common interior radius. Only the missing
shell is charged to the exceptional set. -/
open Set Filter Metric MeasureTheory
open scoped Topology ENNReal Pointwise NNReal
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian

variable {n : ℕ} {S : Set (Model.X n)} {u : Model.X n → Model.X n}
    {x y c : Model.X n} {a r R η : ℝ}

/-- Testing a supporting plane against the obstacle gives a bound
independent of the regularization parameter. At a zero height the
definition of the slope returns the zero vector. -/
theorem envelope_slope_chord_le (hk : IsCompact S) (hc : Convex ℝ S)
    (hR : S ⊆ closedBall 0 R) (hu : Supports (envelope S) u S)
    (δ : ℝ) (hx : x ∈ S) (hy : y ∈ S) :
    2 * inner ℝ (slope (envelope S) u δ x) (y-x) ≤ R := by
  have hnorm (z : Model.X n) (hz : z ∈ S) : ‖z‖ ≤ R := by
    simpa [mem_closedBall] using hR hz
  have hR0 := (norm_nonneg _).trans (hnorm x hx)
  have hlow : -(R^2)/2 ≤ envelope S x := by
    apply envelope_greatest hk (convexOn_const (-(R^2)/2) hc) _ hx
    intro z hz
    linarith only [pow_le_pow_left₀ (norm_nonneg _) (hnorm z hz) 2]
  let d := -2 * envelope S x - ‖x‖^2
  have hd : d ≤ R^2 := by unfold d; linarith only [hlow, sq_nonneg ‖x‖]
  let s := height (envelope S) δ x
  have h0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs : d ≤ s^2 := by
    have he : s^2 = d + δ^2 := Real.sq_sqrt (by
      linarith only [envelope_le hk x hx, sq_nonneg δ])
    rw [he]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have hbound : d ≤ s * R := by
    rcases le_total s R with h|h
    · exact hs.trans (by rw [sq]; exact mul_le_mul_of_nonneg_left h h0)
    · exact hd.trans (by rw [sq]; exact mul_le_mul_of_nonneg_right h hR0)
  have hslack := slack_le hu (envelope_le hk) hx hy
  unfold slack at hslack
  have hid := norm_add_sq_real x (y-x)
  rw [add_sub_cancel] at hid
  have hi : 2 * inner ℝ (x + u x) (y - x) ≤ d := by
    rw [inner_add_left]
    unfold d
    linarith only [hid, hslack, sq_nonneg ‖y-x‖]
  change 2 * inner ℝ (s⁻¹ • (x + u x)) (y-x) ≤ R
  rcases h0.eq_or_lt with h|h
  · rw [← h, inv_zero, zero_smul, inner_zero_left, mul_zero]
    exact hR0
  · rw [real_inner_smul_left, mul_left_comm, inv_mul_le_iff₀ h]
    exact hi.trans hbound

private theorem homothety_add_mem (hc : Convex ℝ S) (hin : closedBall c r ⊆ S)
    (ha : a ∈ Ioo (0:ℝ) 1) (hx : x ∈ restoreSet S c a)
    {v : Model.X n} (hv : ‖v‖ ≤ r) : x + (1-a) • v ∈ S := by
  obtain ⟨y,hy,rfl⟩ := hx
  obtain ⟨z,hz,rfl⟩ := mem_smul_set.mp hy
  have hcv : c + v ∈ S := hin (by simpa [mem_closedBall,dist_eq_norm] using hv)
  simpa only [smul_add, add_assoc] using
    hc hz hcv ha.1.le (sub_nonneg.mpr ha.2.le) (by ring)

private theorem homothety_subset (hc : Convex ℝ S) (hr : 0 < r)
    (hin : closedBall c r ⊆ S) (ha : a ∈ Ioo (0:ℝ) 1) :
    restoreSet S c a ⊆ S := by
  intro x hx
  simpa using homothety_add_mem hc hin ha hx (v := 0) (by simpa using hr.le)

/-- The homothetic core has a uniform directional margin (1-a)r in S.
The slope on this core is at most R / (2(1-a)r). -/
theorem envelope_slope_core_le (hk : IsCompact S) (hc : Convex ℝ S)
    (hr : 0 < r) (hin : closedBall c r ⊆ S) (hR : S ⊆ closedBall 0 R)
    (hu : Supports (envelope S) u S) (δ : ℝ) (ha : a ∈ Ioo (0:ℝ) 1)
    (hx : x ∈ restoreSet S c a) :
    ‖slope (envelope S) u δ x‖ ≤ R / (2 * (1-a) * r) := by
  have hax := homothety_subset hc hr hin ha hx
  have hR0 : 0 ≤ R := dist_nonneg.trans (mem_closedBall.mp (hR hax))
  have h1 : 0 < 1-a := sub_pos.mpr ha.2
  let p := slope (envelope S) u δ x
  change ‖p‖ ≤ _
  by_cases hp : p = 0
  · rw [hp, norm_zero]
    positivity
  have hpn := norm_pos_iff.mpr hp
  have hv : ‖(r / ‖p‖) • p‖ ≤ r := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hpn.ne']
  have hy := homothety_add_mem hc hin ha hx hv
  have hi := envelope_slope_chord_le hk hc hR hu δ hax hy
  change 2 * inner ℝ p (x + (1-a) • ((r / ‖p‖) • p) - x) ≤ R at hi
  rw [add_sub_cancel_left, real_inner_smul_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, sq, ← mul_assoc (r / ‖p‖),
    div_mul_cancel₀ _ hpn.ne'] at hi
  rw [le_div_iff₀ (by positivity)]
  exact le_trans (le_of_eq (by ring)) hi

/-- Exact measure of the discarded shell, with the original ambient
Lebesgue normalization. -/
theorem homothety_shell_volume (hk : IsCompact S) (hc : Convex ℝ S)
    (hr : 0 < r) (hin : closedBall c r ⊆ S) (ha : a ∈ Ioo (0:ℝ) 1) :
    volume.real (S \ restoreSet S c a) = (1 - a^n) * volume.real S := by
  have hm : MeasurableSet (restoreSet S c a) :=
    ((hk.smul a).image (continuous_id.add continuous_const)).measurableSet
  have he : volume (restoreSet S c a) = ENNReal.ofReal (a^n) * volume S := by
    have h := (measurePreserving_add_right volume ((1-a) • c)).measure_preimage
      hm.nullMeasurableSet
    unfold restoreSet at h
    rw [preimage_image_eq _ (add_left_injective _),
      Measure.addHaar_smul_of_nonneg volume ha.1.le] at h
    simpa only [restoreSet, Model.X, finrank_euclideanSpace_fin] using h.symm
  rw [measureReal_sdiff (homothety_subset hc hr hin ha) hm hk.measure_ne_top,
    Measure.real, Measure.real, he, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg ha.1.le _)]
  ring

/-- Explicit tail estimate, before choosing the contraction factor.
No measurability of the chosen support field is assumed. -/
theorem envelope_slope_tail_le (hk : IsCompact S) (hc : Convex ℝ S)
    (hr : 0 < r) (hin : closedBall c r ⊆ S) (hR : S ⊆ closedBall 0 R)
    (hu : Supports (envelope S) u S) (δ : ℝ) (ha : a ∈ Ioo (0:ℝ) 1) :
    volume {x | x ∈ S ∧ R / (2 * (1-a) * r) < ‖slope (envelope S) u δ x‖} ≤
      ENNReal.ofReal ((1 - a^n) * volume.real S) := by
  have hsub : {x | x ∈ S ∧ R / (2 * (1-a) * r) < ‖slope (envelope S) u δ x‖} ⊆
      S \ restoreSet S c a := by
    intro x hx
    exact ⟨hx.1,fun h => hx.2.not_ge (envelope_slope_core_le hk hc hr hin hR hu δ ha h)⟩
  rw [← homothety_shell_volume hk hc hr hin ha, Measure.real,
    ENNReal.ofReal_toReal ((measure_mono Set.sdiff_subset).trans_lt hk.measure_lt_top).ne]
  exact measure_mono hsub

/-- Tightness uniform in the source body, the inball centre, the choice
of supporting field and the regularization parameter. -/
theorem envelope_slope_tight (n : ℕ) (R : ℝ) (hr : 0 < r) (hη : 0 < η) :
    ∃ M : ℝ, 0 < M ∧ ∀ (S : Set (Model.X n)) (c : Model.X n) (u : Model.X n → Model.X n),
      IsCompact S → Convex ℝ S → closedBall c r ⊆ S → S ⊆ closedBall 0 R →
      Supports (envelope S) u S → ∀ δ : ℝ,
        volume {x | x ∈ S ∧ M < ‖slope (envelope S) u δ x‖} ≤ ENNReal.ofReal η := by
  let V := volume.real (closedBall (0 : Model.X n) R)
  let f := fun s : ℝ => (1 - s^n) * V
  have hf : Continuous f := by unfold f; fun_prop
  have hlim : ∀ᶠ s in 𝓝[<] (1:ℝ), f s < η :=
    ((hf.tendsto 1).mono_left nhdsWithin_le_nhds).eventually
      (gt_mem_nhds (by simpa [f] using hη : f 1 < η))
  have hsmall : ∀ᶠ s in 𝓝[<] (1:ℝ), s ∈ Ioo (0:ℝ) 1 := Ioo_mem_nhdsLT zero_lt_one
  obtain ⟨a,ha,he⟩ := (hsmall.and hlim).exists
  have h1 : 0 < 1-a := sub_pos.mpr ha.2
  have hpow : 0 ≤ 1-a^n := sub_nonneg.mpr (pow_le_one₀ ha.1.le ha.2.le)
  let M := (|R| + 1) / (2 * (1-a) * r)
  have hM : R / (2 * (1-a) * r) ≤ M :=
    div_le_div_of_nonneg_right ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))
      (by positivity)
  refine ⟨M,by unfold M; positivity,?_⟩
  intro S c u hk hc hin hR hu δ
  have hsub : {x | x ∈ S ∧ M < ‖slope (envelope S) u δ x‖} ⊆
      {x | x ∈ S ∧ R / (2 * (1-a) * r) < ‖slope (envelope S) u δ x‖} :=
    fun _ hx => ⟨hx.1,hM.trans_lt hx.2⟩
  refine (measure_mono hsub).trans ((envelope_slope_tail_le hk hc hr hin hR hu δ ha).trans ?_)
  have hvol : volume.real S ≤ V := measureReal_mono hR measure_closedBall_lt_top.ne
  exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left hvol hpow).trans he.le)

/-- The corresponding estimate for the actual slope marginals.
The Lipschitz constant is arbitrary and is used only to justify the
change of variables through the measurable map. -/
theorem envelope_slope_map_tight (n : ℕ) (R : ℝ) (hr : 0 < r) (hη : 0 < η) :
    ∃ M : ℝ, 0 < M ∧ ∀ (S : Set (Model.X n)) (c : Model.X n) (u : Model.X n → Model.X n),
      IsCompact S → Convex ℝ S → closedBall c r ⊆ S → S ⊆ closedBall 0 R →
      Supports (envelope S) u S → ∀ {L : ℝ≥0}, LipschitzOnWith L u S → ∀ δ : ℝ, 0 < δ →
      ((volume.restrict S).map (slope (envelope S) u δ)) (closedBall 0 M)ᶜ ≤
        ENNReal.ofReal η := by
  obtain ⟨M,hM,ht⟩ := envelope_slope_tight n R hr hη
  refine ⟨M,hM,?_⟩
  intro S c u hk hc hin hR hu L hl δ hδ
  obtain ⟨_,_,_,_,_,_,_,_,_,hp⟩ := coordinate_bounds hk hδ (envelope_le hk) hu hl
  rw [Measure.map_apply_of_aemeasurable (hp.continuousOn.aemeasurable hk.measurableSet)
    measurableSet_closedBall.compl, Measure.restrict_apply' hk.measurableSet]
  refine (measure_mono ?_).trans (ht S c u hk hc hin hR hu δ)
  intro x hx
  refine ⟨hx.2,?_⟩
  have h : slope (envelope S) u δ x ∉ closedBall 0 M := hx.1
  simpa [mem_closedBall] using h

end Crossing.Contact
end
