module

public import Frontier.FlatTranslations

@[expose] public section

/-! An integral version of the flat-translation criterion for convex
functions which need not be coercive. The proof adapts FlatTranslations,
retaining the old minimizer interfaces without modification. -/

open Set Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace Crossing.Contact

variable {n : ℕ} {g : Model.X n → ℝ} {K : Set (Model.X n)} {a x y : Model.X n}

/-- Equality of the translated integral forces equality in the segment
convexity inequality pointwise, including at the boundary of the body. -/
theorem integral_min_translation_affine (hg : ConvexOn ℝ univ g)
    (hk : Model.body K)
    (hm : ∀ b, (∫ x in K, g x) ≤ ∫ x in K, g (x+b))
    (ha : (∫ x in K, g (x+a)) = ∫ x in K, g x)
    (x : Model.X n) (hx : x ∈ K) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    g (x + t • a) = (1-t) * g x + t * g (x+a) := by
  have hgc := hg.locallyLipschitz.continuous
  let f := fun y => (1-t) * g y + t * g (y+a) - g (y+t • a)
  have hfc : Continuous f := by unfold f; fun_prop
  have hfn (y : Model.X n) : 0 ≤ f y := by
    have h := hg.2 (mem_univ y) (mem_univ (y+a)) (sub_nonneg.mpr ht.2) ht.1
      (sub_add_cancel _ _)
    rw [show (1-t) • y + t • (y+a) = y+t • a by module] at h
    exact sub_nonneg.mpr h
  have hi (b : Model.X n) : IntegrableOn (fun y => g (y+b)) K volume :=
    (hgc.comp (continuous_id.add continuous_const)).continuousOn.integrableOn_compact hk.1
  have hi₀ : IntegrableOn g K volume := hgc.continuousOn.integrableOn_compact hk.1
  have hf : IntegrableOn f K volume := hfc.continuousOn.integrableOn_compact hk.1
  have hz : (∫ y in K, f y) = 0 := by
    refine le_antisymm ?_ (integral_nonneg hfn)
    unfold f
    have hi' : IntegrableOn (fun y => (1-t) * g y + t * g (y+a)) K volume :=
      (hi₀.const_mul (1-t)).add ((hi a).const_mul t)
    rw [integral_sub hi' (hi (t • a)),
      integral_add (hi₀.const_mul (1-t)) ((hi a).const_mul t), integral_const_mul,
      integral_const_mul, ha]
    linarith only [hm (t • a)]
  have hae := (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall hfn) hf).mp hz
  have hsub : K ⊆ closure (interior K) := by
    rw [hk.2.1.closure_interior_eq_closure_of_nonempty_interior hk.2.2]
    exact subset_closure
  have he : f x = 0 := Measure.eqOn_of_ae_eq hae hfc.continuousOn
    continuousOn_const hsub hx
  exact (sub_eq_zero.mp he).symm

/-- Constancy of the increment follows from midpoint equality and convexity.
The proof needs only continuity for the endpoint limits. -/
theorem integral_min_translation_increment (hg : ConvexOn ℝ univ g)
    (hk : Model.body K)
    (hm : ∀ b, (∫ x in K, g x) ≤ ∫ x in K, g (x+b))
    (ha : (∫ x in K, g (x+a)) = ∫ x in K, g x)
    (hx : x ∈ K) (hy : y ∈ K) : g (y+a) - g y = g (x+a) - g x := by
  have hgc := hg.locallyLipschitz.continuous
  let h := fun z => g (z+a)
  have hh : Continuous h := hgc.comp (continuous_id.add continuous_const)
  have hcross (u : Model.X n) (hu : u ∈ K) (w : Model.X n) (hw : w ∈ K) :
      let m := (1/2 : ℝ) • u + (1/2 : ℝ) • w
      g m + h m ≤ h u + g w := by
    intro m
    have hpos : (0 : ℝ) ≤ 1/2 := by norm_num
    have hsum : (1/2 : ℝ) + 1/2 = 1 := by norm_num
    have hmid := integral_min_translation_affine hg hk hm ha m
      (hk.2.1 hu hw hpos hpos hsum) (1/2) ⟨hpos, by norm_num⟩
    have hc := hg.2 (mem_univ (u+a)) (mem_univ w) hpos hpos hsum
    rw [show (1/2 : ℝ) • (u+a) + (1/2 : ℝ) • w = m + (1/2 : ℝ) • a by
      unfold m; module, smul_eq_mul,smul_eq_mul] at hc
    unfold h
    linarith only [hmid,hc]
  exact le_antisymm (cross_midpoint_increment_le hk.2.1 hgc hh hcross hx hy)
    (cross_midpoint_increment_le hk.2.1 hgc hh hcross hy hx)

theorem integral_min_translation_endpoint (hg : ConvexOn ℝ univ g)
    (hk : Model.body K) (hvol : 0 < volume.real K)
    (hm : ∀ b, (∫ x in K, g x) ≤ ∫ x in K, g (x+b))
    (ha : (∫ x in K, g (x+a)) = ∫ x in K, g x) (hx : x ∈ K) :
    g (x+a) = g x := by
  have hgc := hg.locallyLipschitz.continuous
  have hi : IntegrableOn (fun y => g (y+a)) K volume :=
    (hgc.comp (continuous_id.add continuous_const)).continuousOn.integrableOn_compact hk.1
  have hi₀ : IntegrableOn g K volume := hgc.continuousOn.integrableOn_compact hk.1
  have h : (∫ y in K, g (y+a) - g y) = ∫ _y in K, g (x+a) - g x :=
    setIntegral_congr_fun hk.1.measurableSet (fun _ hy =>
      integral_min_translation_increment hg hk hm ha hx hy)
  rw [integral_sub hi hi₀, ha, sub_self, setIntegral_const, smul_eq_mul] at h
  exact sub_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_left hvol.ne')

theorem integral_translation_eq_iff_flat (hg : ConvexOn ℝ univ g)
    (hk : Model.body K) (hvol : 0 < volume.real K)
    (hm : ∀ b, (∫ x in K, g x) ≤ ∫ x in K, g (x+b)) :
    (∫ x in K, g (x+a)) = (∫ x in K, g x) ↔ a ∈ flatTranslations g K := by
  constructor
  · intro hi x hx t ht
    rw [integral_min_translation_affine hg hk hm hi x hx t ht,
      integral_min_translation_endpoint hg hk hvol hm hi hx]
    ring
  · intro hi
    refine setIntegral_congr_fun hk.1.measurableSet (fun x hx => ?_)
    simpa only [one_smul] using hi x hx 1 ⟨zero_le_one, le_rfl⟩

theorem mem_flatTranslations_iff_integral_min (hg : ConvexOn ℝ univ g)
    (hk : Model.body K) (hvol : 0 < volume.real K)
    (hm : ∀ b, (∫ x in K, g x) ≤ ∫ x in K, g (x+b)) :
    a ∈ flatTranslations g K ↔ ∀ x ∈ K, g (x+a) ≤ g x := by
  constructor
  · intro ha x hx
    exact le_of_eq (by simpa only [one_smul] using ha x hx 1 ⟨zero_le_one, le_rfl⟩)
  · intro ha
    have hgc := hg.locallyLipschitz.continuous
    have hi : IntegrableOn (fun y => g (y+a)) K volume :=
      (hgc.comp (continuous_id.add continuous_const)).continuousOn.integrableOn_compact hk.1
    have hi₀ : IntegrableOn g K volume := hgc.continuousOn.integrableOn_compact hk.1
    have he : (∫ x in K, g (x+a)) = ∫ x in K, g x :=
      le_antisymm (setIntegral_mono_on hi hi₀ hk.1.measurableSet ha)
        (hm a)
    intro x hx t ht
    rw [integral_min_translation_affine hg hk hm he x hx t ht,
      integral_min_translation_endpoint hg hk hvol hm he hx]
    ring

theorem flatTranslations_geometry_of_integral_min (hg : ConvexOn ℝ univ g)
    (hk : Model.body K) (hvol : 0 < volume.real K)
    (hm : ∀ b, (∫ x in K, g x) ≤ ∫ x in K, g (x+b)) :
    0 ∈ flatTranslations g K ∧ Convex ℝ (flatTranslations g K) ∧
    IsClosed (flatTranslations g K) := by
  have hf : flatTranslations g K = ⋂ x ∈ K, {a | g (x+a) ≤ g x} := by
    ext a
    simp only [mem_iInter,mem_ofPred_eq,mem_flatTranslations_iff_integral_min hg hk hvol hm]
  have hgc := hg.locallyLipschitz.continuous
  have hclosed : IsClosed (flatTranslations g K) := by
    rw [hf]
    exact isClosed_iInter (fun x => isClosed_iInter (fun _ =>
      isClosed_le (hgc.comp (continuous_const.add continuous_id)) continuous_const))
  refine ⟨(mem_flatTranslations_iff_integral_min hg hk hvol hm).mpr (fun x _ => by simp),?_,hclosed⟩
  · intro a ha b hb s t hs ht hst
    apply (mem_flatTranslations_iff_integral_min hg hk hvol hm).mpr
    intro x hx
    have h₁ := (mem_flatTranslations_iff_integral_min hg hk hvol hm).mp ha x hx
    have h₂ := (mem_flatTranslations_iff_integral_min hg hk hvol hm).mp hb x hx
    have h := hg.2 (mem_univ (x+a)) (mem_univ (x+b)) hs ht hst
    rw [show s • (x+a) + t • (x+b) = x + (s • a + t • b) by
      rw [smul_add,smul_add,add_add_add_comm,← add_smul,hst,one_smul],
      smul_eq_mul,smul_eq_mul] at h
    exact h.trans ((add_le_add (mul_le_mul_of_nonneg_left h₁ hs)
      (mul_le_mul_of_nonneg_left h₂ ht)).trans_eq (by rw [← add_mul,hst,one_mul]))

end Crossing.Contact
end
