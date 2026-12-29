module

public import Frontier.GlobalDrops
public import Mathlib.Tactic.Module

@[expose] public section

/-! An elementary rigidity argument for minimizing translations.
No second derivative or pointwise gradient of the potential is used. -/
open Set Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace Crossing.Contact

variable {n : ℕ} {g : Model.X n → ℝ} {v : ℝ} {K E : Set (Model.X n)}
    {a x y : Model.X n}

/-- Along an evenly spaced subdivision, midpoint convexity compares
one increment of the translated restriction with the next increment of
the original restriction. Telescoping leaves just two endpoint errors. -/
theorem cross_midpoint_increment_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {K : Set X} {x y : X} {f h : X → ℝ} (hc : Convex ℝ K)
    (hf : Continuous f) (hh : Continuous h)
    (hcross : ∀ u ∈ K, ∀ w ∈ K,
      let m := (1/2 : ℝ) • u + (1/2 : ℝ) • w
      f m + h m ≤ h u + f w)
    (hx : x ∈ K) (hy : y ∈ K) :
    h y - f y ≤ h x - f x := by
  let P := fun t : ℝ => (1-t) • x + t • y
  have hP : Continuous P := by unfold P; fun_prop
  let r := fun i : ℕ => 1 / ((i : ℝ)+1)
  have step (N : ℕ) : h (P (1 - r N)) + f (P (r N)) ≤ h x + f y := by
    let z := fun j : ℕ => P ((j : ℝ) * r N)
    have hz (j : ℕ) (hj : j ≤ N+1) : z j ∈ K := by
      have h1 : (j : ℝ) * r N ≤ 1 := by
        unfold r
        rw [← mul_div_assoc,mul_one,div_le_one (by positivity)]
        exact_mod_cast hj
      exact hc hx hy (sub_nonneg.mpr h1) (by unfold r; positivity) (sub_add_cancel _ _)
    have hstep (i : ℕ) (hi : i ≤ N) :
        h (z i) + f (z 1) ≤ h (z 0) + f (z (i+1)) := by
      induction i with
      | zero => exact le_rfl
      | succ i ih =>
        have he : (1/2 : ℝ) • z i + (1/2 : ℝ) • z (i+2) = z (i+1) := by
          unfold z P
          push_cast
          module
        have ht := hcross _ (hz i (by omega)) _ (hz (i+2) (by omega))
        dsimp only at ht
        rw [he] at ht
        linarith only [ih (by omega),ht]
    have he : (N : ℝ) * r N = 1 - r N := by
      unfold r
      field_simp
      ring
    have he' : ((N+1 : ℕ) : ℝ) * r N = 1 := by
      push_cast
      rw [add_mul,he,one_mul,sub_add_cancel]
    have h0 : P 0 = x := by simp [P]
    have h1 : P 1 = y := by simp [P]
    simpa only [z, he', he, Nat.cast_zero, zero_mul, Nat.cast_one, one_mul, h0, h1]
      using hstep N le_rfl
  have hr : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hpr : Tendsto (fun i => P (r i)) atTop (𝓝 x) := by
    simpa only [Function.comp_def,show P 0 = x by simp [P]] using (hP.tendsto 0).comp hr
  have hpl : Tendsto (fun i => P (1-r i)) atTop (𝓝 y) := by
    have ht : Tendsto (fun i => 1-r i) atTop (𝓝 1) := by simpa using hr.const_sub 1
    simpa only [Function.comp_def,show P 1 = y by simp [P]] using (hP.tendsto 1).comp ht
  have hlim := le_of_tendsto (((hh.tendsto _).comp hpl).add ((hf.tendsto _).comp hpr))
    (Eventually.of_forall step)
  linarith only [hlim]

theorem body_translate_energy (hg : Model.potential g) (hk : Model.body K)
    (a : Model.X n) :
    Model.energy g ((fun z => z+a) '' K) =
      (((Model.perimeter K).toReal + ∫ x in K, g (x+a) : ℝ) : EReal) := by
  have hc : IsCompact ((fun z => z+a) '' K) := hk.1.image (continuous_id.add continuous_const)
  have hf : Model.finitePerimeter ((fun z => z+a) '' K) :=
    ⟨hc.measurableSet, by rw [perimeter_translation]; exact body_perimeter_lt_top hk⟩
  have he : MeasurableEmbedding (fun z => z+a) :=
    (MeasurableEquiv.addRight a).measurableEmbedding
  rw [energy_eq_real_bounded hf hc.isBounded hg, perimeter_translation,
    (measurePreserving_add_right volume a).setIntegral_image_emb he]

theorem minimizer_translate_iff_integral (hg : Model.potential g)
    (hk : Model.body K) (hm : Model.minimizer g v K)
    (he : Model.adm v E) (ha : E =ᵐ[volume] ((fun z => z+a) '' K)) :
    Model.minimizer g v E ↔ (∫ x in K, g (x+a)) = ∫ x in K, g x := by
  have heq : Model.energy g E = Model.energy g K ↔
      (∫ x in K, g (x+a)) = ∫ x in K, g x := by
    rw [energy_congr_ae g ha,body_translate_energy hg hk,
      energy_eq_real_bounded hm.1.2.1 hk.1.isBounded hg,EReal.coe_eq_coe_iff,add_right_inj]
  rw [← heq]
  constructor
  · intro h
    exact le_antisymm (h.2.2.2 _ hm.1) (hm.2.2.2 _ h.1)
  · intro h
    refine ⟨he,?_⟩
    rw [h]
    exact hm.2

theorem integral_le_integral_translate (hg : Model.potential g)
    (hk : Model.body K) (hm : Model.minimizer g v K) (a : Model.X n) :
    (∫ x in K, g x) ≤ ∫ x in K, g (x+a) := by
  have hc : IsCompact ((fun z => z+a) '' K) := hk.1.image (continuous_id.add continuous_const)
  have hadm : Model.adm v ((fun z => z+a) '' K) :=
    ⟨hm.1.1,⟨hc.measurableSet, by rw [perimeter_translation];exact hm.1.2.1.2⟩,
      (volume_translated hk.1.measurableSet a).trans hm.1.2.2⟩
  have h := hm.2.2.2 _ hadm
  rw [body_translate_energy hg hk, energy_eq_real_bounded hm.1.2.1 hk.1.isBounded hg,
    EReal.coe_le_coe_iff] at h
  exact le_of_add_le_add_left h

/-- Equality of the translated integral forces equality in the segment
convexity inequality pointwise, including at the boundary of the body. -/
theorem minimizing_translation_affine (hg : Model.potential g)
    (hk : Model.body K) (hm : Model.minimizer g v K)
    (ha : (∫ x in K, g (x+a)) = ∫ x in K, g x)
    (x : Model.X n) (hx : x ∈ K) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    g (x + t • a) = (1-t) * g x + t * g (x+a) := by
  have hgc := hg.1.locallyLipschitz.continuous
  let f := fun y => (1-t) * g y + t * g (y+a) - g (y+t • a)
  have hfc : Continuous f := by unfold f; fun_prop
  have hfn (y : Model.X n) : 0 ≤ f y := by
    have h := hg.1.2 (mem_univ y) (mem_univ (y+a)) (sub_nonneg.mpr ht.2) ht.1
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
    linarith only [integral_le_integral_translate hg hk hm (t • a)]
  have hae := (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall hfn) hf).mp hz
  have hsub : K ⊆ closure (interior K) := by
    rw [hk.2.1.closure_interior_eq_closure_of_nonempty_interior hk.2.2]
    exact subset_closure
  have he : f x = 0 := Measure.eqOn_of_ae_eq hae hfc.continuousOn
    continuousOn_const hsub hx
  exact (sub_eq_zero.mp he).symm

/-- Constancy of the increment follows from midpoint equality and convexity.
The proof needs only continuity for the endpoint limits. -/
theorem minimizing_translation_increment (hg : Model.potential g)
    (hk : Model.body K) (hm : Model.minimizer g v K)
    (ha : (∫ x in K, g (x+a)) = ∫ x in K, g x)
    (hx : x ∈ K) (hy : y ∈ K) : g (y+a) - g y = g (x+a) - g x := by
  have hgc := hg.1.locallyLipschitz.continuous
  let h := fun z => g (z+a)
  have hh : Continuous h := hgc.comp (continuous_id.add continuous_const)
  have hcross (u : Model.X n) (hu : u ∈ K) (w : Model.X n) (hw : w ∈ K) :
      let m := (1/2 : ℝ) • u + (1/2 : ℝ) • w
      g m + h m ≤ h u + g w := by
    intro m
    have hpos : (0 : ℝ) ≤ 1/2 := by norm_num
    have hsum : (1/2 : ℝ) + 1/2 = 1 := by norm_num
    have hmid := minimizing_translation_affine hg hk hm ha m
      (hk.2.1 hu hw hpos hpos hsum) (1/2) ⟨hpos, by norm_num⟩
    have hc := hg.1.2 (mem_univ (u+a)) (mem_univ w) hpos hpos hsum
    rw [show (1/2 : ℝ) • (u+a) + (1/2 : ℝ) • w = m + (1/2 : ℝ) • a by
      unfold m; module, smul_eq_mul,smul_eq_mul] at hc
    unfold h
    linarith only [hmid,hc]
  exact le_antisymm (cross_midpoint_increment_le hk.2.1 hgc hh hcross hx hy)
    (cross_midpoint_increment_le hk.2.1 hgc hh hcross hy hx)

theorem minimizing_translation_endpoint (hg : Model.potential g)
    (hk : Model.body K) (hm : Model.minimizer g v K)
    (ha : (∫ x in K, g (x+a)) = ∫ x in K, g x) (hx : x ∈ K) :
    g (x+a) = g x := by
  have hgc := hg.1.locallyLipschitz.continuous
  have hi : IntegrableOn (fun y => g (y+a)) K volume :=
    (hgc.comp (continuous_id.add continuous_const)).continuousOn.integrableOn_compact hk.1
  have hi₀ : IntegrableOn g K volume := hgc.continuousOn.integrableOn_compact hk.1
  have h : (∫ y in K, g (y+a) - g y) = ∫ _y in K, g (x+a) - g x :=
    setIntegral_congr_fun hk.1.measurableSet (fun _ hy =>
      minimizing_translation_increment hg hk hm ha hx hy)
  rw [integral_sub hi hi₀, ha, sub_self, setIntegral_const, smul_eq_mul, Measure.real,
    hm.1.2.2, ENNReal.toReal_ofReal hm.1.1.le] at h
  exact sub_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_left hm.1.1.ne')

/-- A₀ in the translation classification, with all boundary base points
and both endpoints of each segment included. -/
def flatTranslations (g : Model.X n → ℝ) (K : Set (Model.X n)) : Set (Model.X n) :=
  {a | ∀ x ∈ K, ∀ t ∈ Icc (0 : ℝ) 1, g (x + t • a) = g x}

theorem minimizing_translate_iff_flat (hg : Model.potential g)
    (hk : Model.body K) (hm : Model.minimizer g v K)
    (he : Model.adm v E) (ha : E =ᵐ[volume] ((fun z => z+a) '' K)) :
    Model.minimizer g v E ↔ a ∈ flatTranslations g K := by
  rw [minimizer_translate_iff_integral hg hk hm he ha]
  constructor
  · intro hi x hx t ht
    rw [minimizing_translation_affine hg hk hm hi x hx t ht,
      minimizing_translation_endpoint hg hk hm hi hx]
    ring
  · intro hi
    refine setIntegral_congr_fun hk.1.measurableSet (fun x hx => ?_)
    simpa only [one_smul] using hi x hx 1 ⟨zero_le_one, le_rfl⟩

theorem mem_flatTranslations_iff (hg : Model.potential g)
    (hk : Model.body K) (hm : Model.minimizer g v K) :
    a ∈ flatTranslations g K ↔ ∀ x ∈ K, g (x+a) ≤ g x := by
  constructor
  · intro ha x hx
    exact le_of_eq (by simpa only [one_smul] using ha x hx 1 ⟨zero_le_one, le_rfl⟩)
  · intro ha
    have hgc := hg.1.locallyLipschitz.continuous
    have hi : IntegrableOn (fun y => g (y+a)) K volume :=
      (hgc.comp (continuous_id.add continuous_const)).continuousOn.integrableOn_compact hk.1
    have hi₀ : IntegrableOn g K volume := hgc.continuousOn.integrableOn_compact hk.1
    have he : (∫ x in K, g (x+a)) = ∫ x in K, g x :=
      le_antisymm (setIntegral_mono_on hi hi₀ hk.1.measurableSet ha)
        (integral_le_integral_translate hg hk hm a)
    intro x hx t ht
    rw [minimizing_translation_affine hg hk hm he x hx t ht,
      minimizing_translation_endpoint hg hk hm he hx]
    ring

theorem flatTranslations_geometry (hg : Model.potential g)
    (hk : Model.body K) (hm : Model.minimizer g v K) :
    0 ∈ flatTranslations g K ∧ Convex ℝ (flatTranslations g K) ∧
    IsClosed (flatTranslations g K) ∧ IsCompact (flatTranslations g K) := by
  have hf : flatTranslations g K = ⋂ x ∈ K, {a | g (x+a) ≤ g x} := by
    ext a
    simp only [mem_iInter,mem_ofPred_eq,mem_flatTranslations_iff hg hk hm]
  have hgc := hg.1.locallyLipschitz.continuous
  have hclosed : IsClosed (flatTranslations g K) := by
    rw [hf]
    exact isClosed_iInter (fun x => isClosed_iInter (fun _ =>
      isClosed_le (hgc.comp (continuous_const.add continuous_id)) continuous_const))
  refine ⟨(mem_flatTranslations_iff hg hk hm).mpr (fun x _ => by simp),?_,hclosed,?_⟩
  · intro a ha b hb s t hs ht hst
    apply (mem_flatTranslations_iff hg hk hm).mpr
    intro x hx
    have h₁ := (mem_flatTranslations_iff hg hk hm).mp ha x hx
    have h₂ := (mem_flatTranslations_iff hg hk hm).mp hb x hx
    have h := hg.1.2 (mem_univ (x+a)) (mem_univ (x+b)) hs ht hst
    rw [show s • (x+a) + t • (x+b) = x + (s • a + t • b) by
      rw [smul_add,smul_add,add_add_add_comm,← add_smul,hst,one_smul],
      smul_eq_mul,smul_eq_mul] at h
    exact h.trans ((add_le_add (mul_le_mul_of_nonneg_left h₁ hs)
      (mul_le_mul_of_nonneg_left h₂ ht)).trans_eq (by rw [← add_mul,hst,one_mul]))
  · obtain ⟨x,hx⟩ := hk.2.2.mono interior_subset
    obtain ⟨R,hR⟩ := hg.2 (g x + 1)
    refine (isCompact_closedBall 0 (R + ‖x‖)).of_isClosed_subset hclosed ?_
    intro a ha
    have hs := (mem_flatTranslations_iff hg hk hm).mp ha x hx
    have hr : ‖x+a‖ < R := by
      by_contra! h
      linarith only [hs,hR _ h]
    rw [Metric.mem_closedBall,dist_zero_right]
    calc
      ‖a‖ = ‖(x+a)-x‖ := by rw [add_sub_cancel_left]
      _ ≤ ‖x+a‖ + ‖x‖ := norm_sub_le _ _
      _ ≤ R + ‖x‖ := add_le_add_left hr.le _

end Crossing.Contact
end
