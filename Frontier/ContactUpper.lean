module

public import Frontier.RegularizedComparison
public import Frontier.ForwardTest
public import LiMath.Geometry.Trace26
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.Analysis.Convex.Jensen

@[expose] public section

/-!
Crossing Structure L05, L06 replay. R22 §§3–5, R30 lines 245–267 and 375–398.
The analytic input ContactMotion is stated below the operator proof.
-/
open Set MeasureTheory MeasureTheory.Measure Submodule
open scoped NNReal ENNReal Topology
noncomputable section

namespace Crossing.Contact
open Crossing.MetricOT

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
variable {ι : Type*} [Fintype ι]

def q (S : Module.End ℝ X) (x : X) : ℝ := inner ℝ x (S x)

/-- Tangent projection for a unit vector, also used for shorter vectors. -/
def P (z : X) : Module.End ℝ X :=
  1 - (innerSL ℝ z).toLinearMap.smulRight z

theorem P_apply (z x : X) : P z x = x - inner ℝ z x • z := rfl

theorem P_symm (z : X) : (P z).IsSymmetric := by
  intro x y
  rw [P_apply, P_apply, inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_comm z x, mul_comm]

theorem P_tangent {z : X} (hz : ‖z‖ = 1) (x : X) : inner ℝ z (P z x) = 0 := by
  rw [P_apply, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hz]
  ring

theorem P_sq {z : X} (hz : ‖z‖ = 1) : P z * P z = P z := by
  apply LinearMap.ext
  intro v
  rw [Module.End.mul_apply, P_apply z (P z v), P_tangent hz, zero_smul, sub_zero]

theorem P_nonneg {z : X} (hz : ‖z‖ ≤ 1) (x : X) : 0 ≤ q (P z) x := by
  have h : |inner ℝ z x| ≤ ‖x‖ :=
    (abs_real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_right hz
      (norm_nonneg _)).trans_eq (one_mul _))
  have hh : (inner ℝ z x)^2 ≤ ‖x‖^2 := sq_le_sq.mpr (by rwa [abs_of_nonneg (norm_nonneg x)])
  rw [q, P_apply, inner_sub_right, real_inner_smul_right, real_inner_comm z x,
    real_inner_self_eq_norm_sq, ← sq]
  exact sub_nonneg.mpr hh

/-- Affine differences in a subspace remain there after centering. -/
theorem centered_mem (V : Submodule ℝ X) (w : ι → ℝ) (a : ι → X) (base : X)
    (hm : ∑ i, w i = 1) (ha : ∀ i, a i - base ∈ V) (i : ι) :
    a i - (∑ j, w j • a j) ∈ V := by
  have ht : (∑ j, w j • (a j - base)) ∈ V :=
    V.sum_mem (fun j _ => V.smul_mem _ (ha j))
  rw [show (∑ j, w j • (a j - base)) = (∑ j, w j • a j) - base by
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hm, one_smul]] at ht
  have hd := V.sub_mem (ha i) ht
  rwa [show a i - base - ((∑ j, w j • a j) - base) = a i - (∑ j, w j • a j) by abel] at hd

/-- Jensen with the reversed sign on a single affine slice. No symmetry
    of S is needed, since the mixed terms are averaged explicitly. -/
theorem mean_slice (V : Submodule ℝ X) (S : Module.End ℝ X)
    (hV : ∀ v ∈ V, q S v ≤ 0) (w : ι → ℝ) (a : ι → X) (base : X)
    (hw : ∀ i, 0 ≤ w i) (hm : ∑ i, w i = 1) (ha : ∀ i, a i - base ∈ V) :
    ∑ i, w i * q S (a i) ≤ q S (∑ i, w i • a i) := by
  let m := ∑ i, w i • a i
  let c := fun i => (inner ℝ (a i) (S m) + inner ℝ m (S (a i))) / 2
  apply LiMath.Geometry.Trace26.signed_average w (fun i => q S (a i)) c (q S m) hw hm
  · have h₁ : ∑ i, w i * inner ℝ (a i) (S m) = q S m := by
      change _ = inner ℝ (∑ i, w i • a i) (S m)
      rw [sum_inner]
      simp only [real_inner_smul_left]
    have h₂ : ∑ i, w i * inner ℝ m (S (a i)) = q S m := by
      change _ = inner ℝ m (S (∑ i, w i • a i))
      rw [_root_.map_sum, inner_sum]
      simp only [map_smul, real_inner_smul_right]
    simp only [c, ← mul_div_assoc, mul_add, ← Finset.sum_div, Finset.sum_add_distrib,
      h₁, h₂]
    ring
  · intro i
    have h : q S (a i - m) ≤ 0 := hV _ (centered_mem V w a base hm ha i)
    rw [q, map_sub, inner_sub_left, inner_sub_right, inner_sub_right] at h
    simp only [c, q]
    linarith only [h]

variable [FiniteDimensional ℝ X]

theorem trace_P (S : Module.End ℝ X) (z : X) :
    LinearMap.trace ℝ X (S * P z) = LinearMap.trace ℝ X S - q S z := by
  have hh : S * (innerSL ℝ z).toLinearMap.smulRight z =
      (innerSL ℝ z).toLinearMap.smulRight (S z) := by
    apply LinearMap.ext
    intro v
    change S (inner ℝ z v • z) = inner ℝ z v • S z
    rw [map_smul]
  rw [P, mul_sub, mul_one, hh, map_sub, LinearMap.trace_smulRight]
  rfl

/-- A reflection is defined even for coincident normals. -/
def house (a b : X) : Module.End ℝ X :=
  (Submodule.reflection (ℝ ∙ (a - b))ᗮ).toLinearEquiv.toLinearMap

omit [FiniteDimensional ℝ X] in
theorem house_props {a b : X} (h : ‖a‖ = ‖b‖) :
    house a b a = b ∧ house a b * house a b = 1 ∧ (house a b).IsSymmetric := by
  let U := Submodule.reflection (ℝ ∙ (a - b))ᗮ
  have hu (x : X) : U (U x) = x := Submodule.reflection_reflection _ _
  refine ⟨Submodule.reflection_sub h, ?_, ?_⟩
  · apply LinearMap.ext
    intro x
    exact hu x
  · intro x y
    change inner ℝ (U x) y = inner ℝ x (U y)
    have he := U.inner_map_map x (U y)
    rw [hu] at he
    exact he

omit [FiniteDimensional ℝ X] in
theorem house_move {a b : X} {V : Submodule ℝ X} (h : a - b ∈ V) (v : X) :
    house a b v - v ∈ V := by
  change (Submodule.reflection (ℝ ∙ (a - b))ᗮ) v - v ∈ V
  rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply,
    neg_sub, sub_right_comm, sub_self, zero_sub]
  rw [two_smul]
  exact V.neg_mem (V.add_mem (V.smul_mem _ h) (V.smul_mem _ h))

omit [FiniteDimensional ℝ X] in
/-- Use projected ambient vectors, so that summation never needs a
    measurable choice of bases of the varying tangent spaces. -/
theorem common_slice {a b : X} {V : Submodule ℝ X} (he : ‖a‖ = ‖b‖)
    (h : a - b ∈ V) (v : X) : P b (house a b v) - P a v ∈ V := by
  obtain ⟨hu, hu2, hs⟩ := house_props he
  have hb : house a b b = a := by
    exact (congrArg (house a b) hu.symm).trans (DFunLike.congr_fun hu2 a)
  have hi : inner ℝ b (house a b v) = inner ℝ a v := by rw [← hs b v, hb]
  rw [P_apply, P_apply, hi]
  have hmem := V.add_mem (house_move h v) (V.smul_mem (inner ℝ a v) h)
  rw [smul_sub] at hmem
  convert hmem using 1
  abel

def pull (O : Module.End ℝ X) (b : X) (A : Module.End ℝ X) : Module.End ℝ X :=
  O * (P b * A * P b) * O

omit [FiniteDimensional ℝ X] in
theorem pull_eval {O : Module.End ℝ X} (hs : O.IsSymmetric)
    (b : X) (A : Module.End ℝ X) (x : X) :
    q (pull O b A) x = q A (P b (O x)) := by
  simp only [q, pull, Module.End.mul_apply]
  rw [← hs x (P b (A (P b (O x)))), ← P_symm b (O x) (A (P b (O x)))]

theorem pull_trace {O : Module.End ℝ X} (ho : O * O = 1)
    {b : X} (hb : ‖b‖ = 1) (A : Module.End ℝ X) :
    LinearMap.trace ℝ X (pull O b A) = LinearMap.trace ℝ X A - q A b := by
  rw [pull, LinearMap.trace_mul_cycle, ho, one_mul, LinearMap.trace_mul_cycle,
    P_sq hb, LinearMap.trace_mul_comm, trace_P]

theorem trace_order {A B : Module.End ℝ X} (h : ∀ v, q A v ≤ q B v) :
    LinearMap.trace ℝ X A ≤ LinearMap.trace ℝ X B := by
  have h₁ : (1 : Module.End ℝ X).IsSymmetric := fun _ _ => rfl
  have h₂ : ∀ x : X, 0 ≤ inner ℝ ((1 : Module.End ℝ X) x) x := by
    intro x
    change 0 ≤ inner ℝ x x
    rw [real_inner_self_eq_norm_sq]
    exact sq_nonneg _
  have hn : ∀ v, 0 ≤ inner ℝ ((B - A) v) v := by
    intro v
    rw [real_inner_comm, LinearMap.sub_apply, inner_sub_right]
    exact sub_nonneg.mpr (h v)
  have ht := trace_test_nonneg (B - A) 1 hn h₁ h₂
  rw [mul_one, map_sub] at ht
  exact sub_nonneg.mp ht

omit [FiniteDimensional ℝ X] in
theorem q_sum (w : ι → ℝ) (A : ι → Module.End ℝ X) (v : X) :
    q (∑ i, w i • A i) v = ∑ i, w i * q (A i) v := by
  simp only [q, LinearMap.sum_apply, LinearMap.smul_apply, inner_sum,
    real_inner_smul_right]

/-- Abstract contact inequality. S is allowed to be indefinite away from
    the chord space. A i is the shape operator extended by zero in the
    normal direction. The input on all tangent velocities is the
    second variation of the moving barycenter, not a trace inequality. -/
theorem reflected_trace (S : Module.End ℝ X) (R : ℝ) (w : ι → ℝ)
    (ν : ι → X) (A : ι → Module.End ℝ X) (j : ι) (V : Submodule ℝ X)
    (hw : ∀ i, 0 ≤ w i) (hm : ∑ i, w i = 1) (hu : ∀ i, ‖ν i‖ = 1)
    (ha : ∀ i, A i (ν i) = 0)
    (hd : ∀ i, ν i - ν j ∈ V) (hV : ∀ y ∈ V, q S y ≤ 0)
    (hmove : ∀ v : ι → X, (∀ i, inner ℝ (ν i) (v i) = 0) →
      q S (∑ i, w i • v i) ≤ ∑ i, w i * q (R • A i - 1) (v i)) :
    (Module.finrank ℝ X : ℝ) - 1 + LinearMap.trace ℝ X S - q S (∑ i, w i • ν i) ≤
      R * ∑ i, w i * LinearMap.trace ℝ X (A i) := by
  let O := fun i => house (ν j) (ν i)
  let D := fun i => R • A i - (1 : Module.End ℝ X)
  have he (i : ι) : ‖ν j‖ = ‖ν i‖ := (hu j).trans (hu i).symm
  have ho (i : ι) : O i * O i = 1 := (house_props (he i)).2.1
  have hs (i : ι) : (O i).IsSymmetric := (house_props (he i)).2.2
  have ht :
      LinearMap.trace ℝ X (∑ i, w i • pull (O i) (ν i) S) ≤
      LinearMap.trace ℝ X (∑ i, w i • pull (O i) (ν i) (D i)) := by
    apply trace_order
    intro x
    let v := fun i => P (ν i) (O i x)
    have hv (i : ι) : v i - P (ν j) x ∈ V :=
      common_slice (he i) (by simpa only [neg_sub] using V.neg_mem (hd i)) x
    have h := (mean_slice V S hV w v (P (ν j) x) hw hm hv).trans
      (hmove v (fun i => P_tangent (hu i) _))
    rw [q_sum, q_sum]
    have ev (i : ι) (B : Module.End ℝ X) :
        q (pull (O i) (ν i) B) x = q B (v i) := pull_eval (hs i) _ _ _
    simp only [ev]
    exact h
  have hleft (i : ι) :
      LinearMap.trace ℝ X (pull (O i) (ν i) S) =
        LinearMap.trace ℝ X S - q S (ν i) := pull_trace (ho i) (hu i) _
  have hright (i : ι) :
      LinearMap.trace ℝ X (pull (O i) (ν i) (D i)) =
        R * LinearMap.trace ℝ X (A i) - ((Module.finrank ℝ X : ℝ) - 1) := by
    have hq : q (D i) (ν i) = -1 := by
      change inner ℝ (ν i) (R • A i (ν i) - ν i) = -1
      rw [ha i, smul_zero, zero_sub, inner_neg_right, real_inner_self_eq_norm_sq, hu i]
      ring
    rw [pull_trace (ho i) (hu i), hq]
    simp only [D, map_sub, map_smul, smul_eq_mul, LinearMap.trace_one]
    ring
  have hc (c : ℝ) : ∑ i, w i * c = c := by rw [← Finset.sum_mul, hm, one_mul]
  have hscale (i : ι) :
      w i * (R * LinearMap.trace ℝ X (A i)) =
        R * (w i * LinearMap.trace ℝ X (A i)) := by ring
  simp only [_root_.map_sum, map_smul, smul_eq_mul, hleft, hright, mul_sub,
    Finset.sum_sub_distrib, hc, hscale] at ht
  rw [← Finset.mul_sum] at ht
  linarith only [ht, mean_slice V S hV w ν (ν j) hw hm hd]

/-- A pointwise interface for analytic and geometric obligations.
    No bound on tr S, tr L or the transport loss is an input. -/
def ContactMotion (K : Set X) (f : X → ℝ) (x u : X) (R : ℝ)
    (S : Module.End ℝ X) : Prop :=
  ∃ (k : ℕ) (w : Fin (k+1) → ℝ) (ν : Fin (k+1) → X)
    (A : Fin (k+1) → Module.End ℝ X) (V : Submodule ℝ X),
    (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧
    (∀ i, ‖ν i‖ = 1) ∧ (∀ i, A i (ν i) = 0) ∧
    (∀ i, -u + R • ν i ∈ K) ∧
    (∀ i, LinearMap.trace ℝ X (A i) = f (-u + R • ν i)) ∧
    (∑ i, w i • (-u + R • ν i)) = x ∧
    (∀ i, ν i - ν 0 ∈ V) ∧ (∀ y ∈ V, q S y ≤ 0) ∧
    (∀ v : Fin (k+1) → X, (∀ i, inner ℝ (ν i) (v i) = 0) →
      q S (∑ i, w i • v i) ≤ ∑ i, w i * q (R • A i - 1) (v i))

/-- Nonnegativity of f can be deduced later, for the genuine Hessian. -/
theorem contact_bound {K : Set X} {f : X → ℝ} {x u : X} {R : ℝ}
    {S : Module.End ℝ X} (hf : ConcaveOn ℝ K f) (hp : 0 < R)
    (h : ContactMotion K f x u R S) :
    (Module.finrank ℝ X : ℝ) - 1 + LinearMap.trace ℝ X S - q S (R⁻¹ • (x+u)) ≤
      R * f x := by
  obtain ⟨k,w,ν,A,V,hw,hm,hu,ha,hk,hfA,hx,hd,hV,hmove⟩ := h
  have ht := reflected_trace S R w ν A 0 V hw hm hu ha hd hV hmove
  have hj := hf.le_map_sum (t := Finset.univ) (w := w) (p := fun i => -u + R • ν i)
    (fun i _ => hw i) hm (fun i _ => hk i)
  rw [hx] at hj
  simp only [smul_eq_mul] at hj
  have he : R • (∑ i, w i • ν i) = x + u := by
    have hswap (i : Fin (k+1)) : w i • R • ν i = R • w i • ν i := smul_comm _ _ _
    simp only [smul_add, Finset.sum_add_distrib, ← Finset.sum_smul, hm,
      one_smul, hswap, ← Finset.smul_sum] at hx
    rw [← hx]
    abel
  have hz : R⁻¹ • (x+u) = ∑ i, w i • ν i := by
    rw [← he, inv_smul_smul₀ hp.ne']
  rw [hz]
  simp only [hfA] at ht
  exact ht.trans (mul_le_mul_of_nonneg_left hj hp.le)

/-- The radius is computed from the support. -/
def radius (F : X → ℝ) (u : X → X) (x : X) : ℝ :=
  Real.sqrt (‖x + u x‖^2 - 2 * F x - ‖x‖^2)

variable {K : Set X} {F : X → ℝ} {u : X → X} {x : X}

omit [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] in
theorem radius_sq (hx : F x ≤ -(‖x‖^2)/2) :
    radius F u x ^ 2 = ‖x + u x‖^2 - 2 * F x - ‖x‖^2 :=
  Real.sq_sqrt (by nlinarith only [hx, sq_nonneg ‖x + u x‖])

omit [FiniteDimensional ℝ X] in
theorem enclosed (hm : ∀ y ∈ K, F y ≤ -(‖y‖^2)/2)
    (hs : ∀ y ∈ K, F x + inner ℝ (u x) (y-x) ≤ F y) (hx : x ∈ K)
    (y : X) (hy : y ∈ K) : ‖y + u x‖ ≤ radius F u x := by
  have he : ‖y + u x‖^2 ≤ radius F u x ^ 2 := by
    rw [radius_sq (u := u) (hm x hx), norm_add_sq_real, norm_add_sq_real,
      real_inner_comm (u x) y, real_inner_comm (u x) x]
    have h := hs y hy
    rw [inner_sub_right] at h
    linarith only [h, hm y hy]
  have hn : 0 ≤ radius F u x := Real.sqrt_nonneg _
  nlinarith only [he, hn, norm_nonneg (y + u x)]

omit [FiniteDimensional ℝ X] in
/-- A fixed chord suffices for the constant, with no diameter attainment. -/
theorem chord_bound (hm : ∀ y ∈ K, F y ≤ -(‖y‖^2)/2)
    (hs : ∀ y ∈ K, F x + inner ℝ (u x) (y-x) ≤ F y) (hx : x ∈ K)
    {a b : X} (ha : a ∈ K) (hb : b ∈ K) : dist a b / 2 ≤ radius F u x := by
  have hd : dist a b ≤ ‖a + u x‖ + ‖b + u x‖ := by
    rw [dist_eq_norm]
    have e := norm_sub_le (a + u x) (b + u x)
    rwa [show a + u x - (b + u x) = a - b by abel] at e
  linarith only [hd, enclosed hm hs hx a ha, enclosed hm hs hx b hb]

/-- Extract the trace formula by a rank-one contraction. -/
theorem trace_split {L T : Module.End ℝ X} {R r δ : ℝ} {Z z : X}
    (hr : 0 < r) (hr2 : r^2 = R^2 + δ^2)
    (hz : Z = (R/r) • z) (hl : L = r⁻¹ • (1 + P Z * T)) :
    LinearMap.trace ℝ X L - r⁻¹ =
      ((Module.finrank ℝ X : ℝ) - 1 + LinearMap.trace ℝ X T - q T z) / r
        + δ^2 * q T z / r^3 := by
  have hq : q T Z = (R/r)^2 * q T z := by
    rw [hz, q, q, map_smul, real_inner_smul_left, real_inner_smul_right]
    ring
  rw [hl, map_smul, smul_eq_mul, map_add, LinearMap.trace_one,
    LinearMap.trace_mul_comm ℝ (P Z) T, trace_P, hq]
  rw [show δ^2 = r^2 - R^2 by linarith only [hr2]]
  field_simp
  ring

/-- The scalar remainder has a constant independent of the smoothing
    parameter. Both signs of the quadratic value are allowed. -/
theorem uniform_error {a f R r ρ C d δ : ℝ} (hρ : 0 < ρ) (hR : ρ ≤ R)
    (hr : R ≤ r) (hc : 0 ≤ C) (hd : d ≤ C) (hf : 0 ≤ f) (ha : a ≤ R*f) :
    a/r + δ^2*d/r^3 ≤ f + (C/ρ^3)*δ^2 := by
  have hp := (hρ.trans_le hR).trans_le hr
  have h₁ : a/r ≤ f := (div_le_iff₀ hp).mpr
    (ha.trans ((mul_le_mul_of_nonneg_right hr hf).trans_eq (mul_comm r f)))
  have h₂ : d/r^3 ≤ C/ρ^3 := calc
    d/r^3 ≤ C/r^3 := div_le_div_of_nonneg_right hd (by positivity)
    _ ≤ C/ρ^3 := div_le_div_of_nonneg_left hc (by positivity)
      (pow_le_pow_left₀ hρ.le (hR.trans hr) 3)
  apply add_le_add h₁
  rw [mul_div_assoc, mul_comm (C / ρ^3)]
  exact mul_le_mul_of_nonneg_left h₂ (sq_nonneg δ)

/-- One does not need an independent positivity assumption on f
    for the convex differential S. -/
theorem sign_from_trace {S : Module.End ℝ X} {z : X} {R f : ℝ}
    (hn : 1 ≤ Module.finrank ℝ X) (hp : 0 < R) (hz : ‖z‖ ≤ 1)
    (hs : ∀ v : X, 0 ≤ inner ℝ (S v) v)
    (ht : (Module.finrank ℝ X : ℝ) - 1 + LinearMap.trace ℝ X S - q S z ≤ R*f) :
    0 ≤ f := by
  have hq (v : X) : 0 ≤ inner ℝ (P z v) v := by
    rw [real_inner_comm]
    exact P_nonneg hz v
  have hb := trace_test_nonneg S (P z) hs (P_symm _) hq
  rw [trace_P] at hb
  have hn' : (1 : ℝ) ≤ Module.finrank ℝ X := by exact_mod_cast hn
  exact nonneg_of_mul_nonneg_right (by linarith only [ht,hb,hn'] : 0 ≤ R*f) hp

open Crossing.Jacobian
omit [FiniteDimensional ℝ X] in
/-- Identify the scalar regularization and the *same* normal as in L04. -/
theorem scale_normal {s R δ : ℝ} {p v : X} (hs : 0 < s) (hp : 0 < R)
    (hr : s^2 + ‖v‖^2 = R^2 + δ^2) (hv : s • p = v) :
    (s * W p)^2 = R^2 + δ^2 ∧
    normal p = (R / (s * W p)) • (R⁻¹ • v) := by
  constructor
  · rw [← hr, ← hv, norm_smul, Real.norm_of_nonneg hs.le, mul_pow, W_sq]
    ring
  · rw [normal, ← hv, smul_smul, smul_smul]
    congr 1
    have hw := W_pos p
    field_simp

omit [FiniteDimensional ℝ X] in
theorem q_op_bound (T : X →L[ℝ] X) {z : X} (hz : ‖z‖ ≤ 1) :
    q T.toLinearMap z ≤ ‖T‖ := by
  calc
    _ ≤ |inner ℝ z (T z)| := le_abs_self _
    _ ≤ ‖z‖ * ‖T z‖ := abs_real_inner_le_norm _ _
    _ ≤ 1 * (‖T‖ * 1) := mul_le_mul hz ((T.le_opNorm z).trans
      (mul_le_mul_of_nonneg_left hz (norm_nonneg T))) (norm_nonneg _) (by positivity)
    _ = _ := by ring

variable {f : X → ℝ} {δ : ℝ} {L : ℝ≥0} {a b : X}

/-- Eliminate the upper-trace input at each common differentiability
    point. The bound uses the old Lipschitz constant and one fixed chord. -/
theorem upper_at (hn : 1 ≤ Module.finrank ℝ X)
    (ha : a ∈ K) (hb : b ∈ K) (hab : a ≠ b) (hk : IsCompact K)
    (hf : ConcaveOn ℝ K f) (hδ : 0 < δ)
    (hm : ∀ x ∈ K, F x ≤ -(‖x‖^2)/2)
    (hF : ∀ x ∈ K, ∀ y ∈ K, F x + inner ℝ (u x) (y-x) ≤ F y)
    (hu : LipschitzOnWith L u K)
    (hi : x ∈ interior K)
    (hg : HasGradientAt (fun y => -height F δ y) (slope F u δ x) x)
    (hdp : DifferentiableAt ℝ (slope F u δ) x) (hdu : DifferentiableAt ℝ u x)
    (hmotion : ContactMotion K f x (u x) (radius F u x) (fderiv ℝ u x).toLinearMap) :
    let p := slope F u δ
    let Lx := (fderiv ℝ (normal ∘ p) x).toLinearMap
    let β := (height F δ x * W (p x))⁻¹
    LinearMap.trace ℝ X Lx - β ≤ f x + ((L : ℝ)/(dist a b/2)^3)*δ^2 := by
  intro p Lx β
  let R := radius F u x
  let s := height F δ x
  let z := R⁻¹ • (x + u x)
  let r := s * W (p x)
  let T := (fderiv ℝ u x).toLinearMap
  have hx : x ∈ K := interior_subset hi
  have hρ : 0 < dist a b / 2 := half_pos (dist_pos.mpr hab)
  have hρR : dist a b / 2 ≤ R := chord_bound hm (hF x hx) hx ha hb
  have hR : 0 < R := hρ.trans_le hρR
  have hz : ‖z‖ ≤ 1 := by
    rw [show z = R⁻¹ • (x + u x) by rfl, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hR.le), inv_mul_le_iff₀ hR, mul_one]
    exact enclosed hm (hF x hx) hx x hx
  obtain ⟨hsq, hs, hsp, _⟩ := coordinate_bounds hk hδ hm hF hu
  have hpos : 0 < s := hδ.trans_le (hs x hx)
  have hr : 0 < r := mul_pos hpos (W_pos _)
  have hsum : s^2 + ‖x + u x‖^2 = R^2 + δ^2 := by
    dsimp only [s, R]
    rw [hsq x hx, radius_sq (u := u) (hm x hx)]
    ring
  obtain ⟨hr2, hZ⟩ := scale_normal hpos hR hsum (hsp x hx)
  have hRr : R ≤ r := by
    have h₂ : r^2 = R^2 + δ^2 := hr2
    nlinarith only [h₂, sq_nonneg δ, hr, hR]
  obtain ⟨_, hBG, hL, _, _⟩ := metric_of_coordinate hi hF hsp hpos hg hdp hdu
  have hrepr : Lx = r⁻¹ • (1 + P (normal (p x)) * T) := by
    change (fderiv ℝ (normal ∘ slope F u δ) x).toLinearMap = _
    rw [hL, mul_smul, hBG]
    rfl
  have ht := contact_bound hf hR hmotion
  have hsT : ∀ v, 0 ≤ inner ℝ (T v) v :=
    slope_deriv_nonneg hF hi hdu.hasFDerivAt.hasFDerivWithinAt
  have hsign := sign_from_trace hn hR hz hsT ht
  have hd : q T z ≤ (L : ℝ) := (q_op_bound (fderiv ℝ u x) hz).trans
    (norm_fderiv_le_of_lipschitzOn ℝ (mem_interior_iff_mem_nhds.mp hi) hu)
  change LinearMap.trace ℝ X Lx - r⁻¹ ≤ _
  rw [trace_split hr hr2 hZ hrepr]
  exact uniform_error hρ hρR hRr L.coe_nonneg hd hsign ht

/-- Actual shift, not an implication awaiting an upper trace estimate. -/
def Applied (G H U Lx D : Module.End ℝ X) (β fx err : ℝ) : Prop :=
  let c := fx - LinearMap.trace ℝ X Lx + err
  LinearMap.trace ℝ X Lx - β ≤ fx + err ∧
  (∃ N : Module.End ℝ X, N * (H * G) = 1 ∧ (H * G) * N = 1 ∧
    G * N = U ∧ D * U = Lx * N ∧ TraceBounds (H * G) N Lx β c) ∧
  ∀ Q : Module.End ℝ X, Q.IsSymmetric → (∀ y, 0 ≤ inner ℝ y (Q y)) →
    0 ≤ LinearMap.trace ℝ X ((Lx + c • (1 : Module.End ℝ X)) * (Q * G))

theorem apply_shift {G H U Lx D : Module.End ℝ X} {β fx err : ℝ}
    (h : Pointwise G H U Lx D β)
    (ht : LinearMap.trace ℝ X Lx - β ≤ fx + err) : Applied G H U Lx D β fx err := by
  refine ⟨ht, ?_, fun _ hs hp => h.forward_nonneg ht hs hp⟩
  obtain ⟨_, _, _, _, _, N, _, _, _, _, _, hmn, hnm, hgn, hdu, _, _, _, _, hc⟩ := h
  exact ⟨N, hnm, hmn, hgn, hdu, (hc fx err ht).2.1⟩

open Crossing.OT Crossing.Alex
variable [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [μ.IsAddHaarMeasure] {E : Set X} {R : ℝ≥0}

/-- Given the moving-contact data, the regularized test bound and
    trace comparison use the same maps as the two Jacobian identities.
    No pointwise trace upper estimate is assumed. -/
theorem contact_comparison
    (hk : IsCompact K) (hc : Convex ℝ K) (hint : (interior K).Nonempty)
    (he : MeasurableSet E) (hR : ∀ y ∈ E, ‖y‖ ≤ R) (hmass : μ K = μ E)
    (hδ : 0 < δ) (hm : ∀ x ∈ K, F x ≤ -(‖x‖^2) / 2)
    (hF : ∀ x ∈ K, ∀ y ∈ K, F x + inner ℝ (u x) (y - x) ≤ F y)
    (hu : LipschitzOnWith L u K)
    (hn : 1 ≤ Module.finrank ℝ X) (ha : a ∈ K) (hb : b ∈ K) (hab : a ≠ b)
    (hf : ConcaveOn ℝ K f)
    (hmotion : ∀ᵐ x ∂μ.restrict K,
      ContactMotion K f x (u x) (radius F u x) (fderiv ℝ u x).toLinearMap) :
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
  obtain ⟨C, φ, Φ, ψ, H, U, hfor, hback, h, hg, hpt⟩ :=
    regularized_comparison hk hc hint he hR hmass hδ hm hF hu
  have hfr : ∀ᵐ x ∂μ, x ∉ frontier K := by
    rw [ae_iff]
    simpa using hc.addHaar_frontier μ
  refine ⟨C, φ, Φ, ψ, H, U, hfor, hback, h, hg, ?_⟩
  filter_upwards [ae_restrict_mem hk.measurableSet, ae_restrict_of_ae hfr,
    hu.ae_differentiableWithinAt (μ := μ) hk.measurableSet,
    h.slope, hpt, hmotion] with x hx hnf hdu hdp hcmp hmvt
  have hi : x ∈ interior K := by
    by_contra he'
    exact hnf ⟨subset_closure hx, he'⟩
  have hn' := mem_interior_iff_mem_nhds.mp hi
  have ht := upper_at hn ha hb hab hk hf hδ hm hF hu hi (hg x hi)
    (hdp.1.hasFDerivAt hn').differentiableAt (hdu.differentiableAt hn') hmvt
  exact ⟨hcmp.1, hcmp.2, apply_shift hcmp.2 ht⟩

end Crossing.Contact
end
