module

public import Frontier.ContactUpper
public import Mathlib.Tactic.Choose
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.InnerProductSpace.Calculus

@[expose] public section

/-!
L06, R31 §3 lines 229–274. Route from an attained roof and the
differential of the outer normal to the actual contact data in L05.
No choice of a second variation inequality or vanishing subspace is
part of the input. The C² boundary chart implementation is still open.
-/
open Set Filter MeasureTheory MeasureTheory.Measure
open scoped Topology NNReal ENNReal
noncomputable section

namespace Crossing.Contact
open Crossing.Jacobian Crossing.MetricOT

/-- Only a first derivative near the origin and its derivative at the
origin are required. No continuity of the second derivative is used. -/
theorem peak_second {g d : ℝ → ℝ} {a : ℝ}
    (hmax : IsLocalMax g 0)
    (hd : ∀ᶠ t in 𝓝 0, HasDerivAt g (d t) t) (ha : HasDerivAt d a 0) :
    a ≤ 0 := by
  have dz : d 0 = 0 := hmax.hasDerivAt_eq_zero hd.self_of_nhds
  by_contra! hp
  have he : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t⁻¹ * d t := by
    simpa only [smul_eq_mul, zero_add, dz, sub_zero, mem_Ioi] using
      (ha.tendsto_slope_zero_right.eventually (Ioi_mem_nhds hp))
  have he' : ∀ᶠ t in 𝓝 (0:ℝ), 0 < t → 0 < d t := by
    have h := eventually_nhdsWithin_iff.mp he
    filter_upwards [h] with t ht ht'
    exact pos_of_mul_pos_right (ht ht') (inv_pos.mpr ht').le
  have hall : ∀ᶠ t in 𝓝 (0:ℝ),
      HasDerivAt g (d t) t ∧ (0 < t → 0 < d t) ∧ g t ≤ g 0 :=
    hd.and (he'.and (show ∀ᶠ t in 𝓝 (0:ℝ), g t ≤ g 0 from hmax))
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp hall
  let b := ε/2
  have hb : 0 < b := half_pos hε
  have hI : Icc 0 b ⊆ Metric.ball (0:ℝ) ε := by
    intro t ht
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
    exact ht.2.trans_lt (half_lt_self hε)
  have hc : ContinuousOn g (Icc 0 b) :=
    fun t ht => (hball (hI ht)).1.continuousAt.continuousWithinAt
  -- A minimum can be chosen away from 0, since g b ≤ g 0.
  obtain ⟨c,hc',hcpos,hmin⟩ : ∃ c ∈ Icc 0 b, 0 < c ∧ IsMinOn g (Icc 0 b) c := by
    obtain ⟨t,ht,hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hb.le) hc
    rcases ht.1.eq_or_lt with h | h
    · subst t
      have hle : g b ≤ g 0 := (hball (hI (right_mem_Icc.mpr hb.le))).2.2
      exact ⟨b, right_mem_Icc.mpr hb.le, hb,
        isMinOn_iff.mpr fun s hs => hle.trans (isMinOn_iff.mp hmin s hs)⟩
    · exact ⟨t,ht,h,hmin⟩
  -- The direction towards 0 is feasible even if the minimum is at b.
  have hcone := sub_mem_posTangentConeAt_of_segment_subset
    ((convex_Icc (𝕜 := ℝ) 0 b).segment_subset hc' (left_mem_Icc.mpr hb.le))
  have hder := hball (hI hc')
  have hnonneg := hmin.isLocalMinOn.hasFDerivWithinAt_nonneg
    hder.1.hasFDerivAt.hasFDerivWithinAt hcone
  change 0 ≤ (0 - c) * d c at hnonneg
  exact (not_lt.mpr hnonneg) (mul_neg_of_neg_of_pos (sub_neg.mpr hcpos) (hder.2.1 hcpos))

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {ι : Type*} [Fintype ι] {K : Set X} {F f : X → ℝ} {u : X → X} {x y : X}

def Supports (F : X → ℝ) (u : X → X) (K : Set X) : Prop :=
  ∀ x ∈ K, ∀ y ∈ K, F x + inner ℝ (u x) (y-x) ≤ F y

/-- Attainment by positive weights. No stationarity, prescribed sphere,
normals, or curvature data enter this definition. -/
def Attained (K : Set X) (F : X → ℝ) (x : X) : Prop :=
  ∃ (k : ℕ) (w : Fin (k+1) → ℝ) (p : Fin (k+1) → X),
    (∀ i, 0 < w i) ∧ (∑ i, w i = 1) ∧ (∀ i, p i ∈ K) ∧
    (∑ i, w i • p i) = x ∧ F x + ∑ i, w i * (‖p i‖^2 / 2) = 0

def Outer (K : Set X) (y n : X) : Prop :=
  y ∈ K ∧ ‖n‖ = 1 ∧ ∀ z ∈ K, inner ℝ n (z-y) ≤ 0

def skin (K : Set X) := {y | ∃ n, Outer K y n}

/-- A genuine tangent velocity can be realized by a curve in the
supporting boundary. The acceleration is *not* prescribed. -/
def Arc (K : Set X) (N : X → X) (y v : X) : Prop :=
  ∃ (c d : ℝ → X) (a : X),
    c 0 = y ∧ d 0 = v ∧ HasDerivAt d a 0 ∧
    ∀ᶠ t in 𝓝 0, Outer K (c t) (N (c t)) ∧ HasDerivAt c (d t) t

/-- Local geometric interface, independent of F, u and any transport.
Only the derivative along the supporting boundary is used. -/
def BoundaryLaw [FiniteDimensional ℝ X] (K : Set X) (f : X → ℝ) : Prop :=
  ∃ N : X → X, ∀ y n, Outer K y n →
    N y = n ∧ ∃ D : X →L[ℝ] X,
      HasFDerivWithinAt N D (skin K) y ∧
      LinearMap.trace ℝ X (D.toLinearMap * P n) = f y ∧
      ∀ v, inner ℝ n v = 0 → Arc K N y v

def slack (F : X → ℝ) (u : X → X) (x y : X) :=
  F x + inner ℝ (u x) (y - x) + ‖y‖^2 / 2

theorem slack_le (hs : Supports F u K) (hm : ∀ z ∈ K, F z ≤ -(‖z‖^2)/2)
    (hx : x ∈ K) (hy : y ∈ K) : slack F u x y ≤ 0 := by
  unfold slack
  linarith only [hs x hx y hy, hm y hy]

theorem weighted_slack (F : X → ℝ) (u : X → X) (w : ι → ℝ) (p : ι → X)
    (hw : ∑ i, w i = 1) (hx : ∑ i, w i • p i = x) :
    ∑ i, w i * slack F u x (p i) = F x + ∑ i, w i * (‖p i‖^2 / 2) := by
  have he : ∑ i, w i * inner ℝ (u x) (p i - x) = 0 := by
    have hb : ∑ i, w i • (p i - x) = 0 := by
      simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hw, hx,
        one_smul, sub_self]
    have ht := congrArg (inner ℝ (u x)) hb
    simpa only [inner_sum, real_inner_smul_right, inner_zero_right] using ht
  have hconst : ∑ i, w i * F x = F x := by rw [← Finset.sum_mul, hw, one_mul]
  simp only [slack, mul_add, Finset.sum_add_distrib, he, hconst, add_zero]

theorem contacts_equal (hs : Supports F u K) (hm : ∀ z ∈ K, F z ≤ -(‖z‖^2)/2)
    (hx : x ∈ K) (w : ι → ℝ) (p : ι → X) (hw : ∀ i, 0 < w i)
    (h1 : ∑ i, w i = 1) (hp : ∀ i, p i ∈ K) (hmix : ∑ i, w i • p i = x)
    (hval : F x + ∑ i, w i * (‖p i‖^2/2) = 0) (i : ι) :
    slack F u x (p i) = 0 := by
  have hle (j : ι) (_ : j ∈ Finset.univ) :
      w j * slack F u x (p j) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (hw j).le (slack_le hs hm hx (hp j))
  have he := (weighted_slack F u w p h1 hmix).trans hval
  have hz := (Finset.sum_eq_zero_iff_of_nonpos hle).mp he i (Finset.mem_univ i)
  exact (mul_eq_zero.mp hz).resolve_left (hw i).ne'

variable [FiniteDimensional ℝ X]

/-- The derivative of the gap at every support contact kills the
contact displacement on the left. No relative interior argument. -/
theorem contact_orthogonal (hs : Supports F u K)
    (hm : ∀ z ∈ K, F z ≤ -(‖z‖^2)/2) (hc : ContinuousOn u K)
    (hi : x ∈ interior K) (hy : y ∈ K) (he : slack F u x y = 0)
    {T : X →L[ℝ] X} (ht : HasFDerivAt u T x) (v : X) :
    inner ℝ (T v) (y-x) = 0 := by
  let c := fun t : ℝ => x + t • v
  have h0 : c 0 = x := by simp [c]
  have hd : HasDerivAt c v 0 := by
    simpa only [one_smul, c] using
      ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x
  have hg := gradient_of_support_field hs hc hi
  have hf : HasDerivAt (F ∘ c) (inner ℝ (u x) v) 0 :=
    hg.hasFDerivAt.comp_hasDerivAt_of_eq 0 hd h0.symm
  have hu := ht.comp_hasDerivAt_of_eq 0 hd h0.symm
  have hb : HasDerivAt (fun t => y - c t) (-v) 0 := hd.const_sub y
  have hpeak : IsLocalMax (fun t => F (c t) + inner ℝ (u (c t)) (y-c t)) 0 := by
    have hh : ∀ᶠ t in 𝓝 (0:ℝ), c t ∈ K :=
      hd.continuousAt.eventually (show ∀ᶠ z in 𝓝 (c 0), z ∈ K by
        rw [h0]; exact mem_interior_iff_mem_nhds.mp hi)
    change ∀ᶠ t in 𝓝 (0:ℝ),
      F (c t) + inner ℝ (u (c t)) (y-c t) ≤
        F (c 0) + inner ℝ (u (c 0)) (y-c 0)
    filter_upwards [hh] with t h
    rw [h0]
    have ht' := slack_le hs hm h hy
    unfold slack at ht' he
    linarith only [ht',he]
  have hz := hpeak.hasDerivAt_eq_zero (hf.add (hu.inner ℝ hb))
  simp only [Function.comp_apply, h0, inner_neg_right] at hz
  linarith only [hz]

omit [FiniteDimensional ℝ X] in
/-- The actual enclosing sphere furnishes a unit supporting normal. -/
theorem radial_outer (hs : Supports F u K)
    (hm : ∀ z ∈ K, F z ≤ -(‖z‖^2)/2)
    (hx : x ∈ K) (hy : y ∈ K) (he : slack F u x y = 0)
    (hr : 0 < radius F u x) :
    Outer K y ((radius F u x)⁻¹ • (y + u x)) := by
  let r := radius F u x
  have hnorm : ‖y + u x‖ = r := by
    have heq : ‖y + u x‖^2 = r^2 := by
      dsimp only [r]
      rw [radius_sq (u := u) (hm x hx), norm_add_sq_real, norm_add_sq_real,
          real_inner_comm (u x) y, real_inner_comm (u x) x]
      unfold slack at he
      rw [inner_sub_right] at he
      linarith only [he]
    have hr' : 0 < r := hr
    nlinarith only [heq, hr', norm_nonneg (y + u x)]
  refine ⟨hy, ?_, ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), hnorm]
    exact inv_mul_cancel₀ hr.ne'
  · intro z hz
    rw [real_inner_smul_left]
    apply mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hr.le)
    have hb : ‖z + u x‖ ≤ r := enclosed hm (hs x hx) hx z hz
    have hh : inner ℝ (y + u x) (z + u x) ≤ r * r :=
      (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
        (mul_le_mul hnorm.le hb (norm_nonneg _) hr.le))
    have hsq : inner ℝ (y + u x) (y + u x) = r * r := by
      rw [real_inner_self_eq_norm_sq, hnorm, sq]
    rw [show z - y = (z + u x) - (y + u x) by abel, inner_sub_right, hsq]
    exact sub_nonpos.mpr hh


omit [FiniteDimensional ℝ X] in
/-- Along a two-sided boundary arc the supporting normal pairs to zero
with the instantaneous velocity. -/
theorem outer_tangent {c : ℝ → X} {v n : X} {t : ℝ}
    (h : Outer K (c t) n)
    (hk : ∀ᶠ s in 𝓝 t, c s ∈ K) (hd : HasDerivAt c v t) :
    inner ℝ n v = 0 := by
  have hmax : IsLocalMax (fun s => inner ℝ n (c s)) t := by
    change ∀ᶠ s in 𝓝 t, inner ℝ n (c s) ≤ inner ℝ n (c t)
    filter_upwards [hk] with s hs
    have hh := h.2.2 _ hs
    rw [inner_sub_right] at hh
    exact sub_nonpos.mp hh
  simpa using hmax.hasDerivAt_eq_zero ((hasDerivAt_const t n).inner ℝ hd)

omit [FiniteDimensional ℝ X] in
/-- Two extensions agreeing on the supporting boundary give the same
projected derivative. Testing along a single curve per direction avoids
assuming uniqueness of the ambient derivative on a hypersurface. -/
theorem projected_derivative_unique {N N' : X → X} {D D' : X →L[ℝ] X} {n : X}
    (h : ‖n‖ = 1) (heq : EqOn N N' (skin K))
    (hD : HasFDerivWithinAt N D (skin K) y)
    (hD' : HasFDerivWithinAt N' D' (skin K) y)
    (harc : ∀ v, inner ℝ n v = 0 → Arc K N y v) :
    D.toLinearMap * P n = D'.toLinearMap * P n := by
  apply LinearMap.ext
  intro v
  obtain ⟨c,d,a,hc,hd,_,he⟩ := harc (P n v) (P_tangent h v)
  have hs : ∀ᶠ t in 𝓝 (0:ℝ), c t ∈ skin K :=
    he.mono fun t ht => ⟨N (c t),ht.1⟩
  have ht : HasDerivAt c (P n v) 0 := by
    rw [← hd]
    exact he.self_of_nhds.2
  have hh : (N' ∘ c) =ᶠ[𝓝 0] N ∘ c := hs.mono fun _ hm => (heq hm).symm
  have h1 := hD.comp_hasDerivAt_of_eq 0 ht hs hc.symm
  have h2 := hD'.comp_hasDerivAt_of_eq 0 ht hs hc.symm
  exact (h1.congr_of_eventuallyEq hh).unique h2

omit [FiniteDimensional ℝ X] in
/-- Derive the acceleration identity from the normal field along the arc. -/
theorem arc_acceleration {N : X → X} {D : X →L[ℝ] X} {v : X}
    (hD : HasFDerivWithinAt N D (skin K) y) (hv : inner ℝ (N y) v = 0)
    (harc : Arc K N y v) :
    ∃ (c d : ℝ → X) (a : X), c 0 = y ∧ d 0 = v ∧ HasDerivAt d a 0 ∧
      (∀ᶠ t in 𝓝 0, c t ∈ K ∧ HasDerivAt c (d t) t) ∧
      inner ℝ (N y) a = -q (D.toLinearMap * P (N y)) v := by
  obtain ⟨c,d,a,hc,hd,ha,he⟩ := harc
  have hb : ∀ᶠ t in 𝓝 (0:ℝ), c t ∈ K := he.mono fun _ h => h.1.1
  have hskin : ∀ᶠ t in 𝓝 (0:ℝ), c t ∈ skin K :=
    he.mono fun t h => ⟨N (c t),h.1⟩
  have hd0 : HasDerivAt c v 0 := by
    rw [← hd]
    exact he.self_of_nhds.2
  have hn := hD.comp_hasDerivAt_of_eq 0 hd0 hskin hc.symm
  have hz : (fun _ : ℝ => (0:ℝ)) =ᶠ[𝓝 0] fun t => inner ℝ ((N ∘ c) t) (d t) := by
    filter_upwards [he, hb.eventually_nhds] with t ht hnear
    exact (outer_tangent ht.1 hnear ht.2).symm
  have hzero := ((hn.inner ℝ ha).congr_of_eventuallyEq hz).unique
    (hasDerivAt_const (0:ℝ) (0:ℝ))
  simp only [Function.comp_apply, hc, hd] at hzero
  refine ⟨c,d,a,hc,hd,ha,he.mono fun _ h => ⟨h.1.1,h.2⟩, ?_⟩
  rw [q, Module.End.mul_apply, P_apply, hv, zero_smul, sub_zero]
  change inner ℝ (N y) a = -inner ℝ v (D v)
  rw [real_inner_comm (D v) v]
  linarith only [hzero]

/-- A contact supplies the genuine projected derivative and compatible
curves in all tangent directions. -/
def CurvesAt (K : Set X) (y n : X) (A : Module.End ℝ X) : Prop :=
  ∀ v, inner ℝ n v = 0 →
    ∃ (c d : ℝ → X) (a : X), c 0 = y ∧ d 0 = v ∧ HasDerivAt d a 0 ∧
      (∀ᶠ t in 𝓝 0, c t ∈ K ∧ HasDerivAt c (d t) t) ∧ inner ℝ n a = -q A v

theorem curvature_data (h : BoundaryLaw K f) {n : X} (hn : Outer K y n) :
    ∃ A : Module.End ℝ X, A n = 0 ∧ LinearMap.trace ℝ X A = f y ∧ CurvesAt K y n A := by
  obtain ⟨N,hN⟩ := h
  obtain ⟨he,D,hD,ht,hc⟩ := hN y n hn
  refine ⟨D.toLinearMap * P n, ?_, ht, ?_⟩
  · rw [Module.End.mul_apply, P_apply, real_inner_self_eq_norm_sq, hn.2.1,
      one_pow, one_smul, sub_self, map_zero]
  · intro v hv
    have ht' : inner ℝ (N y) v = 0 := by rwa [he]
    simpa only [he] using arc_acceleration hD ht' (hc v hv)

def mean (w : ι → ℝ) (p : ι → X) : X := ∑ i, w i • p i

/-- Differentiate the weighted objective along paths entirely in K.
The derivative near zero is the gradient paired with the barycenter
velocity plus the derivative of the quadratic obstacles. -/
theorem gap_first (F : X → ℝ) (u : X → X) (w : ι → ℝ)
    (c d : ι → ℝ → X) (t : ℝ)
    (hc : ∀ i, HasDerivAt (c i) (d i t) t)
    (hg : HasGradientAt F (u (mean w fun i => c i t)) (mean w fun i => c i t)) :
    HasDerivAt (fun s => F (mean w fun i => c i s) + ∑ i, w i * (‖c i s‖^2 / 2))
      (inner ℝ (u (mean w fun i => c i t)) (mean w fun i => d i t)
        + ∑ i, w i * inner ℝ (c i t) (d i t)) t := by
  have hmean : HasDerivAt (fun s => mean w fun i => c i s)
      (mean w fun i => d i t) t := by
    unfold mean
    exact HasDerivAt.fun_sum (A := fun i s => w i • c i s)
      (fun i _ => (hc i).const_smul (w i))
  have hq (i : ι) : HasDerivAt (fun s => ‖c i s‖^2 / 2) (inner ℝ (c i t) (d i t)) t := by
    convert (hc i).norm_sq.div_const (2:ℝ) using 1
    ring
  have hobj : HasDerivAt (fun s => F (mean w fun i => c i s))
      (inner ℝ (u (mean w fun i => c i t)) (mean w fun i => d i t)) t := by
    have hcomp := hg.hasFDerivAt.comp_hasDerivAt t hmean
    exact hcomp
  exact hobj.add (HasDerivAt.fun_sum (A := fun i s => w i * (‖c i s‖^2 / 2))
    (fun i _ => (hq i).const_mul (w i)))

omit [FiniteDimensional ℝ X] in
/-- Second variation at a single base point of the support field.
All ambient and curve derivatives are actual Fréchet derivatives. -/
theorem gap_second {T : X →L[ℝ] X} (ht : HasFDerivAt u T x)
    (w : ι → ℝ) (p v a : ι → X) (c d : ι → ℝ → X)
    (hx : mean w p = x) (hc : ∀ i, c i 0 = p i) (hd : ∀ i, d i 0 = v i)
    (hc' : ∀ i, HasDerivAt (c i) (v i) 0)
    (ha : ∀ i, HasDerivAt (d i) (a i) 0) :
    HasDerivAt (fun t =>
      inner ℝ (u (mean w fun i => c i t)) (mean w fun i => d i t) +
        ∑ i, w i * inner ℝ (c i t) (d i t))
      (q T.toLinearMap (mean w v) +
        ∑ i, w i * (inner ℝ (p i + u x) (a i) + inner ℝ (v i) (v i))) 0 := by
  let C := fun t => mean w fun i => c i t
  let B := fun t => mean w fun i => d i t
  have hC : HasDerivAt C (mean w v) 0 := by
    exact HasDerivAt.fun_sum (A := fun i s => w i • c i s)
      (u := Finset.univ) (A' := fun i => w i • v i)
      (fun i _ => (hc' i).const_smul (w i))
  have hB : HasDerivAt B (mean w a) 0 := by
    exact HasDerivAt.fun_sum (A := fun i s => w i • d i s)
      (u := Finset.univ) (A' := fun i => w i • a i)
      (fun i _ => (ha i).const_smul (w i))
  have hC0 : C 0 = x := by simpa only [C,hc] using hx
  have hB0 : B 0 = mean w v := by simp only [B,hd]
  have hu := ht.comp_hasDerivAt_of_eq 0 hC hC0.symm
  have hsum : HasDerivAt (fun t => ∑ i, w i * inner ℝ (c i t) (d i t))
      (∑ i, w i * (inner ℝ (p i) (a i) + inner ℝ (v i) (v i))) 0 := by
    apply HasDerivAt.fun_sum (A := fun i s => w i * inner ℝ (c i s) (d i s))
    intro i _
    simpa only [hc, hd] using (((hc' i).inner ℝ (ha i)).const_mul (w i))
  have hfull := (hu.inner ℝ hB).add hsum
  have hm : inner ℝ (u x) (mean w a) = ∑ i, w i * inner ℝ (u x) (a i) := by
    simp only [mean, inner_sum, real_inner_smul_right]
  have hq : inner ℝ (T (mean w v)) (mean w v) = q T.toLinearMap (mean w v) :=
    real_inner_comm _ _
  rw [Function.comp_apply, hC0, hB0, hm, hq] at hfull
  have he :
      (∑ i, w i * inner ℝ (u x) (a i)) + q T.toLinearMap (mean w v) +
        ∑ i, w i * (inner ℝ (p i) (a i) + inner ℝ (v i) (v i)) =
      q T.toLinearMap (mean w v) +
        ∑ i, w i * (inner ℝ (p i + u x) (a i) + inner ℝ (v i) (v i)) := by
    simp only [inner_add_left, mul_add, Finset.sum_add_distrib]
    ring
  rw [he] at hfull
  exact hfull


/-- The objective is maximized at the original representation, even if
the moving representations are no longer minimizing representations. -/
theorem motion_bound (hs : Supports F u K)
    (hm : ∀ z ∈ K, F z ≤ -(‖z‖^2)/2) (hcont : ContinuousOn u K)
    (hi : x ∈ interior K) {T : X →L[ℝ] X} (ht : HasFDerivAt u T x)
    (w : ι → ℝ) (p n : ι → X) (A : ι → Module.End ℝ X) (R : ℝ)
    (hw : ∀ i, 0 ≤ w i) (h1 : ∑ i, w i = 1) (hx : mean w p = x)
    (hval : F x + ∑ i, w i * (‖p i‖^2/2) = 0)
    (hpn : ∀ i, p i + u x = R • n i)
    (hk : ∀ i, CurvesAt K (p i) (n i) (A i))
    (v : ι → X) (hv : ∀ i, inner ℝ (n i) (v i) = 0) :
    q T.toLinearMap (mean w v) ≤ ∑ i, w i * q (R • A i - 1) (v i) := by
  classical
  choose c d a hc hd ha hnear hacc using fun i => hk i (v i) (hv i)
  let C := fun t => mean w fun i => c i t
  have hC : C 0 = x := by simpa only [C,hc] using hx
  have hd0 (i : ι) : HasDerivAt (c i) (v i) 0 := by
    rw [← hd i]
    exact (hnear i).self_of_nhds.2
  have hc0 : HasDerivAt C (mean w v) 0 :=
    HasDerivAt.fun_sum (A := fun i s => w i • c i s)
      (u := Finset.univ) (A' := fun i => w i • v i)
      (fun i _ => (hd0 i).const_smul (w i))
  have hI : ∀ᶠ t in 𝓝 (0:ℝ), C t ∈ interior K :=
    hc0.continuousAt.eventually
      (isOpen_interior.mem_nhds (show C 0 ∈ interior K by rwa [hC]))
  have hJ : ∀ᶠ t in 𝓝 (0:ℝ), ∀ i, c i t ∈ K ∧ HasDerivAt (c i) (d i t) t :=
    eventually_all.mpr hnear
  let g := fun t => F (C t) + ∑ i, w i * (‖c i t‖^2 / 2)
  let g' := fun t => inner ℝ (u (C t)) (mean w fun i => d i t) +
      ∑ i, w i * inner ℝ (c i t) (d i t)
  have hmax : IsLocalMax g 0 := by
    have hg0 : g 0 = 0 := by simpa only [g,hC,hc] using hval
    change ∀ᶠ t in 𝓝 (0:ℝ), g t ≤ g 0
    rw [hg0]
    filter_upwards [hI,hJ] with t hit hjt
    have he := weighted_slack F u w (fun i => c i t) h1 (x := C t) rfl
    unfold g
    rw [← he]
    exact Finset.sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos
      (hw i) (slack_le hs hm (interior_subset hit) (hjt i).1)
  have hg' : ∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt g (g' t) t := by
    filter_upwards [hI,hJ] with t hit hjt
    exact gap_first F u w c d t (fun i => (hjt i).2)
      (gradient_of_support_field hs hcont hit)
  have h₂ := peak_second hmax hg' (gap_second ht w p v a c d hx hc hd hd0 ha)
  have hid (i : ι) :
      w i * (inner ℝ (p i + u x) (a i) + inner ℝ (v i) (v i)) =
        -(w i * q (R • A i - 1) (v i)) := by
    rw [hpn i, real_inner_smul_left, hacc i]
    change w i * (R * (-inner ℝ (v i) (A i (v i))) + inner ℝ (v i) (v i)) =
      -(w i * inner ℝ (v i) (R • A i (v i) - v i))
    rw [inner_sub_right, real_inner_smul_right]
    ring
  simp only [hid, Finset.sum_neg_distrib, ← sub_eq_add_neg] at h₂
  exact sub_nonpos.mp h₂

/-- The annihilator of the range, expressed without any symmetry
assumption on the supplied derivative. -/
def flatSpace (T : X →L[ℝ] X) : Submodule ℝ X where
  carrier := {z | ∀ v, inner ℝ (T v) z = 0}
  zero_mem' := by intro v; exact inner_zero_right _
  add_mem' := by
    intro a b ha hb v
    rw [inner_add_right, ha v, hb v, add_zero]
  smul_mem' := by
    intro c a ha v
    rw [real_inner_smul_right, ha v, mul_zero]

omit [FiniteDimensional ℝ X] in
theorem flat_nonpos (T : X →L[ℝ] X) (v : X) (hv : v ∈ flatSpace T) :
    q T.toLinearMap v ≤ 0 := by
  change inner ℝ v (T v) ≤ 0
  rw [real_inner_comm]
  exact (hv v).le

/-- The main L06 geometric reduction. Neither the motion inequality
nor the flatness statement of ContactMotion is assumed here. -/
theorem motion_of_attained (hs : Supports F u K)
    (hm : ∀ z ∈ K, F z ≤ -(‖z‖^2)/2) (hc : ContinuousOn u K)
    (hi : x ∈ interior K) {T : X →L[ℝ] X} (ht : HasFDerivAt u T x)
    (hr : 0 < radius F u x) (hrep : Attained K F x) (hlaw : BoundaryLaw K f) :
    ContactMotion K f x (u x) (radius F u x) T.toLinearMap := by
  classical
  obtain ⟨k,w,p,hw,h1,hp,hx,hval⟩ := hrep
  let R := radius F u x
  let n := fun i => R⁻¹ • (p i + u x)
  have hsat := contacts_equal hs hm (interior_subset hi) w p hw h1 hp hx hval
  have hn (i : Fin (k+1)) : Outer K (p i) (n i) :=
    radial_outer hs hm (interior_subset hi) (hp i) (hsat i) hr
  choose A hA htrace hcurves using fun i => curvature_data hlaw (hn i)
  have hpn (i : Fin (k+1)) : p i + u x = R • n i := by
    unfold n
    exact (smul_inv_smul₀ hr.ne' (p i + u x)).symm
  have hp' (i : Fin (k+1)) : -u x + radius F u x • n i = p i := by
    change -u x + R • n i = p i
    rw [← hpn i]
    abel
  refine ⟨k,w,n,A,flatSpace T,fun i => (hw i).le,h1,fun i => (hn i).2.1,hA,
    ?_,?_,?_,?_,flat_nonpos T,?_⟩
  · intro i
    rw [hp' i]
    exact hp i
  · intro i
    rw [hp' i]
    exact htrace i
  · simpa only [hp'] using hx
  · intro i v
    have ho (j : Fin (k+1)) :=
      contact_orthogonal hs hm hc hi (hp j) (hsat j) ht v
    have hdiff : n i - n 0 = R⁻¹ • ((p i - x) - (p 0 - x)) := by
      unfold n
      rw [← smul_sub]
      congr 1
      abel
    rw [hdiff, real_inner_smul_right, inner_sub_right, ho i, ho 0, sub_self, mul_zero]
  · exact motion_bound hs hm hc hi ht w p n A R (fun i => (hw i).le)
      h1 hx hval hpn hcurves

/-- R31 Lemma 4, at an interior differentiability point, with explicit
geometric and analytic hypotheses. This statement needs no transport. -/
theorem trace_of_boundary (hs : Supports F u K)
    (hm : ∀ z ∈ K, F z ≤ -(‖z‖^2)/2) (hc : ContinuousOn u K)
    (hi : x ∈ interior K) {T : X →L[ℝ] X} (ht : HasFDerivAt u T x)
    (hr : 0 < radius F u x) (hrep : Attained K F x)
    (hlaw : BoundaryLaw K f) (hf : ConcaveOn ℝ K f) :
    (Module.finrank ℝ X : ℝ) - 1 + LinearMap.trace ℝ X T.toLinearMap -
      q T.toLinearMap ((radius F u x)⁻¹ • (x + u x)) ≤ radius F u x * f x :=
  contact_bound hf hr (motion_of_attained hs hm hc hi ht hr hrep hlaw)

open Crossing.OT Crossing.Alex
variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [μ.IsAddHaarMeasure]
    {E : Set X} {a b : X} {δ : ℝ} {R L : ℝ≥0}

/-- Fixed positive regularization. Boundary geometry and attainment
replace the old a.e. matrix certificate for the very same transports. -/

theorem comparison_of_boundary
    (hk : IsCompact K) (hc : Convex ℝ K) (hint : (interior K).Nonempty)
    (he : MeasurableSet E) (hR : ∀ y ∈ E, ‖y‖ ≤ R) (hmass : μ K = μ E)
    (hδ : 0 < δ) (hm : ∀ x ∈ K, F x ≤ -(‖x‖^2) / 2)
    (hF : ∀ x ∈ K, ∀ y ∈ K, F x + inner ℝ (u x) (y - x) ≤ F y)
    (hu : LipschitzOnWith L u K)
    (hn : 1 ≤ Module.finrank ℝ X) (ha : a ∈ K) (hb : b ∈ K) (hab : a ≠ b)
    (hf : ConcaveOn ℝ K f)
    (hrep : ∀ x ∈ interior K, Attained K F x)
    (hlaw : BoundaryLaw K f) :
    ∃ (C : ℝ≥0) (φ Φ ψ : X → ℝ) (H U : X → X →L[ℝ] X),
      let p := slope F u δ
      let ν := (μ.restrict K).map p
      let σ := μ.restrict E
      UniqueQuadratic ν σ (graphPlan ν (gradient Φ)) ∧
      UniqueQuadratic σ ν (graphPlan σ (gradient ψ)) ∧
      TransportConclusion μ K E p φ Φ ψ H U C R ∧
      (∀ x ∈ interior K, HasGradientAt (fun y => -height F δ y) (p x) x) ∧
      ∀ᵐ x ∂μ.restrict K,
        let G := (fderiv ℝ p x).toLinearMap
        let Hx := (H (p x)).toLinearMap
        let Ux := (U (gradient Φ (p x))).toLinearMap
        let Lx := (fderiv ℝ (normal ∘ p) x).toLinearMap
        let D := (fderiv ℝ normal (p x)).toLinearMap
        let β := (height F δ x * W (p x))⁻¹
        SpectralPair G Hx Ux ∧ Pointwise G Hx Ux Lx D β ∧
        Applied G Hx Ux Lx D β (f x) (((L : ℝ)/(dist a b/2)^3)*δ^2) := by
  apply contact_comparison hk hc hint he hR hmass hδ hm hF hu hn ha hb hab hf
  have hfr : ∀ᵐ x ∂μ, x ∉ frontier K := by
    rw [ae_iff]
    simpa using hc.addHaar_frontier μ
  filter_upwards [ae_restrict_mem hk.measurableSet, ae_restrict_of_ae hfr,
    hu.ae_differentiableWithinAt (μ := μ) hk.measurableSet] with x hx hnf hd
  have hi : x ∈ interior K := by
    by_contra hi'
    exact hnf ⟨subset_closure hx,hi'⟩
  have ht := hd.differentiableAt (mem_interior_iff_mem_nhds.mp hi)
  have hr : 0 < radius F u x :=
    (half_pos (dist_pos.mpr hab)).trans_le (chord_bound hm (hF x hx) hx ha hb)
  exact motion_of_attained hF hm hu.continuousOn hi ht.hasFDerivAt hr (hrep x hi) hlaw

end Crossing.Contact
end
