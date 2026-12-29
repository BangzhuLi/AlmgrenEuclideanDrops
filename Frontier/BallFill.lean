module

public import Frontier.BallCut
public import Frontier.PerimeterScale
public import Frontier.Radius

@[expose] public section

open Set Filter Metric MeasureTheory
open scoped Topology Pointwise ENNReal
noncomputable section
namespace Crossing.Contact

variable {n : ℕ} {A B : Set (Model.X n)} {t ρ h : ℝ}

/-- For disjoint measurable sets the same compactly supported test
controls both terms. No bound on the volumes is needed. -/
theorem perimeter_disjoint_union_le (hA : Model.finitePerimeter A)
    (hB : Model.finitePerimeter B) (hd : Disjoint A B) :
    Model.finitePerimeter (A ∪ B) ∧ (Model.perimeter (A ∪ B)).toReal ≤
      (Model.perimeter A).toReal + (Model.perimeter B).toReal := by
  have hp : Model.perimeter (A ∪ B) ≤
      ENNReal.ofReal ((Model.perimeter A).toReal + (Model.perimeter B).toReal) := by
    unfold Model.perimeter Model.perimeterIn
    refine iSup_le fun Z => iSup_le fun hZ => ENNReal.ofReal_le_ofReal ?_
    have hi := integrable_divField_test hZ
    rw [setIntegral_union hd hB.1 hi.integrableOn hi.integrableOn]
    exact add_le_add
      ((ENNReal.ofReal_le_iff_le_toReal hA.2.ne).mp (le_iSup_of_le Z (le_iSup_of_le hZ le_rfl)))
      ((ENNReal.ofReal_le_iff_le_toReal hB.2.ne).mp (le_iSup_of_le Z (le_iSup_of_le hZ le_rfl)))
  refine ⟨⟨hA.1.union hB.1, hp.trans_lt ENNReal.ofReal_lt_top⟩, ?_⟩
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hp).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

/-- A common bound for all shells of width at most ρ around radii at most
ρ. The set can even be nonmeasurable, since only monotonicity is used. -/
theorem ballFill_shell_volume_le (q : Model.X n) (A : Set (Model.X n))
    (ht : 0 < t) (ht' : t ≤ ρ) (hh : 0 < h) (hh' : h ≤ ρ) :
    (volume (A ∩ (closedBall q (t+h) \ closedBall q t))).toReal ≤
      (n:ℝ) * (volume (closedBall (0 : Model.X n) 1)).toReal * (2*ρ)^(n-1) * h := by
  let D := closedBall q (t+h) \ closedBall q t
  have hD : volume D ≠ ⊤ :=
    ((measure_mono Set.sdiff_subset).trans_lt measure_closedBall_lt_top).ne
  refine (measureReal_mono (Set.inter_subset_right (s := A)) hD).trans ?_
  have hth : 0 < t+h := by positivity
  have hsub : closedBall q t ⊆ closedBall q (t+h) :=
    closedBall_subset_closedBall (le_add_of_nonneg_right hh.le)
  unfold D
  rw [measureReal_sdiff hsub measurableSet_closedBall measure_closedBall_lt_top.ne,
    Measure.addHaar_real_closedBall' volume q hth.le,
    Measure.addHaar_real_closedBall' volume q ht.le]
  have hdim : Module.finrank ℝ (Model.X n) = n := finrank_euclideanSpace_fin
  rw [hdim, ← sub_mul]
  have hp := (le_abs_self _).trans (abs_pow_sub_pow_le (t+h) t n)
  rw [add_sub_cancel_left, abs_of_pos hh, abs_of_pos hth, abs_of_pos ht,
    max_eq_left (le_add_of_nonneg_right hh.le)] at hp
  have hp' := hp.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hth.le (by linarith : t+h ≤ 2*ρ) (n-1)) (by positivity))
  refine (mul_le_mul_of_nonneg_right hp' measureReal_nonneg).trans_eq ?_
  rw [Measure.real]
  ring

/-- The finite perimeter of any translated ball, for the same normalization
of test fields as in the comparison theorem. -/
theorem ballFill_perimeter (hn : 1 ≤ n) (q : Model.X n) (ht : 0 < t) :
    Model.finitePerimeter (closedBall q t) ∧
    (Model.perimeter (closedBall q t)).toReal =
      t^(n-1) * (Model.perimeter (closedBall (0 : Model.X n) 1)).toReal := by
  have htq : (fun x => x + q) '' closedBall (0 : Model.X n) t = closedBall q t := by
    have h := (IsometryEquiv.addRight q).image_closedBall 0 t
    change (fun x => x + q) '' closedBall (0 : Model.X n) t = closedBall (0 + q) t at h
    rwa [zero_add] at h
  have hpq : Model.perimeter (closedBall q t) =
      Model.perimeter (closedBall (0 : Model.X n) t) := by
    rw [← htq, perimeter_translation]
  have hscale : t • closedBall (0 : Model.X n) 1 = closedBall (0 : Model.X n) t := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
      rw [mem_closedBall, dist_zero_right] at hy
      exact mul_le_of_le_one_right ht.le hy
    · intro hx
      refine ⟨t⁻¹ • x, ?_, smul_inv_smul₀ ht.ne' x⟩
      rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht),
        inv_mul_le_iff₀ ht, mul_one]
      simpa [mem_closedBall] using hx
  refine ⟨⟨measurableSet_closedBall, hpq.trans_lt (closedBall_finite_perimeter ht).2⟩, ?_⟩
  rw [hpq, ← hscale, perimeter_smul hn _ ht, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]

/-- Cut the hole before adding the ball. This needs only subadditivity
on disjoint sets, not a general lattice inequality for BV. -/
theorem perimeter_fill_ball_le (hn : 1 ≤ n) (q : Model.X n) (hA : Model.finitePerimeter A)
    (ht : 0 < t) (ht' : t ≤ ρ) :
    Model.finitePerimeter (A ∪ closedBall q t) ∧
    (Model.perimeter (A ∪ closedBall q t)).toReal ≤ (Model.perimeter A).toReal +
      (5 * ((n:ℝ) * (volume (closedBall (0 : Model.X n) 1)).toReal * (2*ρ)^(n-1)) +
        ρ^(n-1) * (Model.perimeter (closedBall (0 : Model.X n) 1)).toReal) := by
  have hρ := ht.trans_le ht'
  let L := (n:ℝ) * (volume (closedBall (0 : Model.X n) 1)).toReal * (2*ρ)^(n-1)
  have hL : 0 ≤ L := by unfold L; positivity
  obtain ⟨hf, hp⟩ := (ballCut (q := q) hA ht hL
    ⟨ρ,hρ, fun _ hh hh' => ballFill_shell_volume_le q A ht ht' hh hh'⟩).2
  obtain ⟨hb, he⟩ := ballFill_perimeter hn q ht
  obtain ⟨hu, hu'⟩ := perimeter_disjoint_union_le hf hb Set.disjoint_sdiff_left
  rw [Set.sdiff_union_self] at hu hu'
  refine ⟨hu, hu'.trans ?_⟩
  rw [he, ← add_assoc]
  exact add_le_add hp (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ ht.le ht' (n-1)) ENNReal.toReal_nonneg)

/-- Uniform small-cost addition of a closed ball. Only the choice of
the radius uses n ≥ 2, since the two error terms are of order ρ^(n-1). -/
theorem exists_small_ball_perimeter_bound (hn : 2 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ ∀ (q : Model.X n) (A : Set (Model.X n)),
      Model.finitePerimeter A → ∀ t : ℝ, 0 < t → t ≤ ρ →
        Model.finitePerimeter (A ∪ closedBall q t) ∧
        (Model.perimeter (A ∪ closedBall q t)).toReal ≤ (Model.perimeter A).toReal + ε := by
  let D := closedBall (0 : Model.X n) 1
  let c := fun r : ℝ =>
    5 * ((n:ℝ) * (volume D).toReal * (2*r)^(n-1)) + r^(n-1) * (Model.perimeter D).toReal
  have hc : Continuous c := by unfold c; fun_prop
  have hz : c 0 = 0 := by simp [c, zero_pow (show n-1 ≠ 0 by omega)]
  have hsmall : ∀ᶠ x in 𝓝[>] (0:ℝ), c x < ε :=
    ((hc.tendsto 0).mono_left nhdsWithin_le_nhds).eventually
      (gt_mem_nhds (by rwa [hz] : c 0 < ε))
  have hpos : ∀ᶠ x in 𝓝[>] (0:ℝ), x ∈ Ioc (0:ℝ) 1 := Ioc_mem_nhdsGT zero_lt_one
  obtain ⟨ρ,⟨hρ,hρ'⟩,he⟩ := (hpos.and hsmall).exists
  refine ⟨ρ,hρ,hρ',?_⟩
  intro q A hA t ht ht'
  obtain ⟨hf,hp⟩ := perimeter_fill_ball_le (by omega : 1 ≤ n) q hA ht ht'
  exact ⟨hf, hp.trans (add_le_add le_rfl he.le)⟩

end Crossing.Contact
end
