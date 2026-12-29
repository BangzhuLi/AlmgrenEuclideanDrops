module

public import Frontier.SignedSupport
public import Frontier.AsymTransfer
public import Frontier.ShearCore

@[expose] public section

/-! An outer layer contracted into the interior shell. -/
open Set Filter MeasureTheory Metric
open scoped Topology NNReal ENNReal Pointwise RealInnerProductSpace
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K E : Set (Model.X n)} {p : Model.X n} {r s V : ℝ}

theorem signedSupport_inball (hn : 1 ≤ n) (hk : Model.body K) (hr : 0 < r)
    (hb : closedBall p r ⊆ K) : signedSupport K p ≤ -r := by
  obtain ⟨u,hu⟩ := signedSupport_max hn hk p
  have h : p + r • u ∈ K := by
    apply hb
    simp [mem_closedBall,dist_eq_norm,norm_smul,hu.1,abs_of_pos hr]
  have hh := signedSupport_lower hk hu (p + r • u)
  rw [add_sub_cancel_left,real_inner_smul_right,real_inner_self_eq_norm_sq,hu.1] at hh
  linarith only [hh,(signedSupport_nonpos_iff hn hk).mpr h]

theorem signed_layer_mass (hn : 1 ≤ n) (hk : Model.body K) (hr : 0 < r)
    (hb : closedBall p r ⊆ K) (hs : s ∈ Ioo (0:ℝ) 1)
    (hsm : (n:ℝ) * s ≤ 1/3)
    (he : E ⊆ {z | signedSupport K z ≤ s*r} \ K) :
    2 * volume.real E ≤ 3 * n * s * volume.real K := by
  let a := 1-s
  have ha : a ∈ Ioo (0:ℝ) 1 := ⟨sub_pos.mpr hs.2,sub_lt_self _ hs.1⟩
  let B := K \ restoreSet K p a
  have hme : MeasurableSet B := hk.1.measurableSet.diff
    ((hk.1.smul a).image (continuous_id.add continuous_const)).measurableSet
  have hfin : volume B ≠ ⊤ := ne_top_of_le_ne_top hk.1.measure_ne_top
    (measure_mono sdiff_subset)
  have hp := measurePreserving_add_right volume ((1-a) • p)
  have hl : a • E ⊆ (fun y => y + (1-a) • p) ⁻¹' B := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_smul_set.mp hy
    have hh : signedSupport K x ≤ s*r := (he hx).1
    constructor
    · apply (signedSupport_nonpos_iff hn hk).mp
      refine ((signedSupport_convex hn hk).2 (mem_univ x) (mem_univ p)
        ha.1.le (sub_nonneg.mpr ha.2.le) (by ring)).trans ?_
      simp only [smul_eq_mul, show 1-a = s by unfold a; ring]
      have h1 := mul_le_mul_of_nonneg_left hh ha.1.le
      have h2 := mul_le_mul_of_nonneg_left (signedSupport_inball hn hk hr hb) hs.1.le
      unfold a at *
      nlinarith only [h1,h2,mul_nonneg (sq_nonneg s) hr.le]
    · rintro ⟨z,hz,hz'⟩
      obtain ⟨w,hw,rfl⟩ := mem_smul_set.mp hz
      have heq := (smul_right_injective (Model.X n) ha.1.ne') (add_right_cancel hz')
      exact (he hx).2 (heq ▸ hw)
  have hv := (measure_mono hl).trans_eq (hp.measure_preimage hme.nullMeasurableSet)
  rw [Measure.addHaar_smul_of_nonneg volume ha.1.le] at hv
  have hu := ENNReal.toReal_mono hfin hv
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (pow_nonneg ha.1.le _)] at hu
  have hh : a^n * volume.real E ≤ volume.real B := by
    simpa only [Measure.real,Model.X,finrank_euclideanSpace_fin] using hu
  have hpow := one_add_mul_le_pow (a := -s) (by linarith [hs.2]) n
  rw [← sub_eq_add_neg] at hpow
  have hl' : 2/3 ≤ a^n := by unfold a; linarith
  have hh' := (mul_le_mul_of_nonneg_right hl' measureReal_nonneg).trans
    (hh.trans (shear_shell_le hk hr hb ha))
  rw [show 1-a = s by unfold a;ring] at hh'
  linarith only [hh']

end Crossing.Contact
end
