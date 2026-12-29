module

public import Frontier.ModulusCenter

@[expose] public section

/-! Paper I E5. A prescribed nonnegative quadratic modulus and all cases
of equality. Neither regularity of the potential beyond convexity nor
coercivity of the centered residual is imposed. -/

open Set Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace Crossing.Contact

variable {n : ℕ} {g : Model.X n → ℝ} {K E : Set (Model.X n)} {m v : ℝ}

theorem convex_min_modulus_bound (hn : 2 ≤ n) (hv : 0 < v)
    (hg : Model.potential g) (hk : Model.convexMin g v K) (he : Model.adm v E)
    (hm : 0 ≤ m) (hc : ConvexOn ℝ univ (modulusResidual g m (Model.center K))) :
    Model.energy g K +
      ((ENNReal.ofReal (m/2) * Model.squareCost K E : ℝ≥0∞) : EReal) ≤ Model.energy g E :=
  (add_le_add le_rfl (EReal.coe_ennreal_le_coe_ennreal_iff.mpr
    (squareCost_le_bregman_of_modulus hg.1 hm hc K E))).trans
      (convex_min_bregman hn hv hg hk he)

theorem modulus_translate_cost_real (hk : IsCompact K) (hm : 0 ≤ m) (a : Model.X n) :
    ((ENNReal.ofReal (m/2) * Model.squareCost K ((fun z => z+a) '' K) : ℝ≥0∞) : EReal) =
      ((m/2 * (volume.real K * ‖a‖^2) : ℝ) : EReal) := by
  rw [squareCost_translate hk, ← ENNReal.ofReal_mul (div_nonneg hm (by norm_num)),
    EReal.coe_ennreal_ofReal, max_eq_left (by positivity)]

theorem modulusResidual_minimizes_integral (hn : 2 ≤ n) (hv : 0 < v)
    (hg : Model.potential g) (hk : Model.convexMin g v K)
    (hm : 0 ≤ m) (hc : ConvexOn ℝ univ (modulusResidual g m (Model.center K)))
    (a : Model.X n) :
    (∫ x in K, modulusResidual g m (Model.center K) x) ≤
      ∫ x in K, modulusResidual g m (Model.center K) (x+a) := by
  obtain ⟨hadm,_,_,hreal⟩ := convex_min_properties (by omega : 1 ≤ n) hv hg hk
  have hvol : 0 < volume.real K := by
    rwa [Measure.real, hk.2.1, ENNReal.toReal_ofReal hv.le]
  have ht : IsCompact ((fun z => z+a) '' K) := hk.1.1.image (continuous_id.add continuous_const)
  have ha : Model.adm v ((fun z => z+a) '' K) :=
    ⟨hv, ⟨ht.measurableSet, by rw [perimeter_translation]; exact hadm.2.1.2⟩,
      (volume_translated hk.1.1.measurableSet a).trans hk.2.1⟩
  have h := convex_min_modulus_bound hn hv hg hk ha hm hc
  rw [body_translate_energy hg hk.1, hreal, modulus_translate_cost_real hk.1.1 hm,
    ← EReal.coe_add, EReal.coe_le_coe_iff] at h
  rw [← sub_nonneg, modulusResidual_translation_difference hg.1.locallyLipschitz.continuous
    hk.1.1 hvol]
  linarith only [h]

theorem modulus_translate_equality_iff_flat (hn : 2 ≤ n) (hv : 0 < v)
    (hg : Model.potential g) (hk : Model.convexMin g v K)
    (hm : 0 ≤ m) (hc : ConvexOn ℝ univ (modulusResidual g m (Model.center K)))
    {a : Model.X n} (ha : E =ᵐ[volume] ((fun z => z+a) '' K)) :
    Model.energy g K +
      ((ENNReal.ofReal (m/2) * Model.squareCost K E : ℝ≥0∞) : EReal) = Model.energy g E ↔
      a ∈ flatTranslations (modulusResidual g m (Model.center K)) K := by
  obtain ⟨_,_,_,hreal⟩ := convex_min_properties (by omega : 1 ≤ n) hv hg hk
  have hvol : 0 < volume.real K := by
    rwa [Measure.real, hk.2.1, ENNReal.toReal_ofReal hv.le]
  rw [energy_congr_ae g ha, squareCost_target_congr_ae ha,
    body_translate_energy hg hk.1, hreal, modulus_translate_cost_real hk.1.1 hm,
    ← EReal.coe_add, EReal.coe_eq_coe_iff, ← integral_translation_eq_iff_flat hc hk.1 hvol
      (modulusResidual_minimizes_integral hn hv hg hk hm hc)]
  have hd := modulusResidual_translation_difference hg.1.locallyLipschitz.continuous
    hk.1.1 hvol m a
  constructor <;> intro h <;> linarith only [h,hd]

/-- E5 for finite-energy competitors. ENNReal multiplication implements
the zero-modulus convention even if the quadratic cost is infinite. -/
theorem convex_min_modulus_equality_iff (hn : 2 ≤ n) (hv : 0 < v)
    (hg : Model.potential g) (hk : Model.convexMin g v K)
    (he : Model.adm v E) (hfin : Model.energy g E < ⊤)
    (hm : 0 ≤ m) (hc : ConvexOn ℝ univ (modulusResidual g m (Model.center K))) :
    Model.energy g K +
      ((ENNReal.ofReal (m/2) * Model.squareCost K E : ℝ≥0∞) : EReal) = Model.energy g E ↔
    ∃ a ∈ flatTranslations (modulusResidual g m (Model.center K)) K,
      E =ᵐ[volume] ((fun z => z+a) '' K) := by
  constructor
  · intro h
    have hb : Model.energy g K + (Model.bregman g K E : EReal) = Model.energy g E :=
      le_antisymm (convex_min_bregman hn hv hg hk he) (h.symm.trans_le
        (add_le_add le_rfl (EReal.coe_ennreal_le_coe_ennreal_iff.mpr
          (squareCost_le_bregman_of_modulus hg.1 hm hc K E))))
    obtain ⟨a,ha⟩ := (convex_min_equality_iff_translate hn hv hg hk he hfin).mp hb
    exact ⟨a,(modulus_translate_equality_iff_flat hn hv hg hk hm hc ha).mp h,ha⟩
  · rintro ⟨a,hflat,ha⟩
    exact (modulus_translate_equality_iff_flat hn hv hg hk hm hc ha).mpr hflat

theorem modulus_flat_geometry (hn : 2 ≤ n) (hv : 0 < v)
    (hg : Model.potential g) (hk : Model.convexMin g v K)
    (hm : 0 ≤ m) (hc : ConvexOn ℝ univ (modulusResidual g m (Model.center K))) :
    let A := flatTranslations (modulusResidual g m (Model.center K)) K
    0 ∈ A ∧ Convex ℝ A ∧ IsClosed A ∧ (m = 0 → IsCompact A) := by
  have hvol : 0 < volume.real K := by
    rwa [Measure.real, hk.2.1, ENNReal.toReal_ofReal hv.le]
  obtain ⟨h₀,hconv,hclosed⟩ := flatTranslations_geometry_of_integral_min hc hk.1 hvol
    (modulusResidual_minimizes_integral hn hv hg hk hm hc)
  refine ⟨h₀,hconv,hclosed,?_⟩
  intro hz
  have hid : modulusResidual g m (Model.center K) = g := by
    funext x
    simp [modulusResidual, hz]
  rw [hid]
  exact (flatTranslations_geometry hg hk.1 (convex_min_global hn hv hg hk)).2.2.2

end Crossing.Contact
end
