module

public import Frontier.UniformSupport
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section
open Set MeasureTheory MeasureTheory.Measure
open scoped ENNReal Pointwise
noncomputable section
namespace Crossing.Contact

variable {n : ℕ} {K : Set (Model.X n)} {g : Model.X n → ℝ} {v m C : ℝ}

/-- A farthest point pulls a quarter-sized copy of the entire body into
the tail. The radius needs no dependence on the diameter of the body. -/
theorem body_subset_of_tail (hk : Model.body K) {R : ℝ}
    (ht : volume (K \ Metric.closedBall 0 R) <
      ENNReal.ofReal ((1 / 4 : ℝ)^n) * volume K) :
    K ⊆ Metric.closedBall 0 (2 * R) := by
  obtain ⟨x,hx,hm⟩ := hk.1.exists_isMaxOn
    (hk.2.2.mono interior_subset) continuous_norm.continuousOn
  have hmax (y) (hy : y ∈ K) : ‖y‖ ≤ ‖x‖ := hm hy
  suffices h : ‖x‖ ≤ 2 * R by
    intro y hy
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (hmax y hy).trans h
  by_contra! h
  let a := (3 / 4 : ℝ) • x
  let T := K \ Metric.closedBall (0 : Model.X n) R
  have hT : MeasurableSet T := hk.1.measurableSet.diff measurableSet_closedBall
  have hs : (1 / 4 : ℝ) • K ⊆ (fun z => a + z) ⁻¹' T := by
    rintro _ ⟨y,hy,rfl⟩
    refine ⟨hk.2.1 hx hy (show 0 ≤ (3 / 4 : ℝ) by norm_num)
      (show 0 ≤ (1 / 4 : ℝ) by norm_num) (by norm_num), ?_⟩
    intro hmem
    change a + (1 / 4 : ℝ) • y ∈ Metric.closedBall 0 R at hmem
    rw [Metric.mem_closedBall, dist_zero_right] at hmem
    have hb := norm_sub_norm_le a (-((1 / 4 : ℝ) • y))
    rw [sub_neg_eq_add, norm_neg] at hb
    have ha : ‖a‖ = (3 / 4 : ℝ) * ‖x‖ := by
      rw [show a = (3 / 4 : ℝ) • x from rfl,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num)]
    rw [ha,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num)] at hb
    linarith only [hb,hmem,h,hmax y hy]
  have hvol := measure_mono (μ := volume) hs
  rw [Measure.addHaar_smul_of_nonneg volume (show 0 ≤ (1 / 4 : ℝ) by norm_num),
    (measurePreserving_add_left volume a).measure_preimage hT.nullMeasurableSet] at hvol
  exact ht.not_ge (by simpa [Model.X,T] using hvol)

/-- Tightness of all measurable sets of a fixed positive volume under an
energy cap. No integrability, finite-perimeter or convexity input on K. -/
theorem potential_energy_tight (hg : Model.potential g) (hv : 0 < v) (C : ℝ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ R : ℝ, 0 < R ∧ ∀ K : Set (Model.X n), MeasurableSet K →
      volume K = ENNReal.ofReal v → Model.energy g K ≤ (C : EReal) →
        volume (K \ Metric.closedBall 0 R) < ENNReal.ofReal δ := by
  let c := sInf (Set.range g)
  let A := (|C - c * v| + 1) / δ
  have hA : 0 < A := div_pos (by positivity) hδ
  have hi : C < A * δ + c * v := by
    rw [show A * δ = |C - c * v| + 1 from div_mul_cancel₀ _ hδ.ne']
    linarith only [le_abs_self (C - c * v)]
  obtain ⟨r,hr⟩ := hg.2 (A + c)
  refine ⟨max r 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
  intro K hk hvol he
  let T := K \ Metric.closedBall (0 : Model.X n) (max r 1)
  have hT : MeasurableSet T := hk.diff measurableSet_closedBall
  by_contra! ht
  have hs : ENNReal.ofReal (A * δ) ≤ ∫⁻ x in K, ENNReal.ofReal (g x - c) := by
    calc
      ENNReal.ofReal (A * δ) = ENNReal.ofReal A * ENNReal.ofReal δ :=
        ENNReal.ofReal_mul hA.le
      _ ≤ ENNReal.ofReal A * volume T := mul_le_mul_of_nonneg_left ht zero_le
      _ = ∫⁻ _ in T, ENNReal.ofReal A := (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ x in T, ENNReal.ofReal (g x - c) := by
        refine setLIntegral_mono' hT fun x hx => ENNReal.ofReal_le_ofReal ?_
        have hx' : x ∉ Metric.closedBall (0 : Model.X n) (max r 1) := hx.2
        rw [Metric.mem_closedBall, dist_zero_right] at hx'
        exact le_sub_iff_add_le.mpr (hr x ((le_max_left _ _).trans (not_le.mp hx').le))
      _ ≤ _ := lintegral_mono_set sdiff_subset
  have ht' : ((A * δ + c * v : ℝ) : EReal) ≤ Model.energy g K := by
    unfold Model.energy
    dsimp only
    rw [hvol, ENNReal.toReal_ofReal hv.le, EReal.coe_add]
    apply add_le_add_left
    have hu := EReal.coe_ennreal_le_coe_ennreal_iff.mpr hs
    rw [EReal.coe_ennreal_ofReal, max_eq_left (mul_pos hA hδ).le] at hu
    exact hu.trans (le_add_of_nonneg_left (EReal.coe_ennreal_nonneg _))
  exact (EReal.coe_lt_coe hi).not_ge (ht'.trans he)

/-- Uniform boundedness of a fixed-volume energy sublevel of convex bodies. -/
theorem potential_body_bound (hg : Model.potential g) (hv : 0 < v) (C : ℝ) :
    ∃ R : ℝ, 0 < R ∧ ∀ K : Set (Model.X n), Model.body K →
      volume K = ENNReal.ofReal v → Model.energy g K ≤ (C : EReal) →
        K ⊆ Metric.closedBall 0 R := by
  obtain ⟨r,hr,h⟩ := potential_energy_tight hg hv C
    (δ := (1/4 : ℝ)^n * v) (by positivity)
  refine ⟨2*r,by positivity,?_⟩
  intro K hk hvol he
  apply body_subset_of_tail hk
  rw [hvol, ← ENNReal.ofReal_mul (by positivity)]
  exact h K hk.1.measurableSet hvol he

theorem uniform_body_bound (hg : Model.uniform g m) (hv : 0 < v) (C : ℝ) :
    ∃ R : ℝ, 0 < R ∧ ∀ K : Set (Model.X n), Model.body K →
      volume K = ENNReal.ofReal v → Model.energy g K ≤ (C : EReal) →
        K ⊆ Metric.closedBall 0 R :=
  potential_body_bound (uniform_potential hg) hv C

end Crossing.Contact
end
