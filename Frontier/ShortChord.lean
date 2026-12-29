module

public import Frontier.SphereGap
public import LiMath.Analysis.DoubleZero

@[expose] public section

/-! A fourth-order bound for the actual normal derivative along a short chord.
The derivative estimates assumed here concern the surface parametrization. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Crossing.Contact
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  {K : Set X} {y z n u : X} {N : X → X} {D : X →L[ℝ] X} {R B H : ℝ}

def bend (D : X →L[ℝ] X) (R : ℝ) : Module.End ℝ X := R • D.toLinearMap - 1

theorem tangent_accel {Y V : ℝ → X} {a : X}
    (hD : HasFDerivWithinAt N D (skin K) (Y 0))
    (he : ∀ᶠ t in 𝓝 (0:ℝ), Outer K (Y t) (N (Y t)) ∧ HasDerivAt Y (V t) t)
    (ha : HasDerivAt V a 0) :
    inner ℝ (N (Y 0)) a = -inner ℝ (V 0) (D (V 0)) := by
  have hb : ∀ᶠ t in 𝓝 (0:ℝ), Y t ∈ K := he.mono fun _ h => h.1.1
  have hskin : ∀ᶠ t in 𝓝 (0:ℝ), Y t ∈ skin K := he.mono fun t h => ⟨_,h.1⟩
  have hn := hD.comp_hasDerivAt_of_eq 0 he.self_of_nhds.2 hskin rfl
  have hz : (fun _ : ℝ => (0:ℝ)) =ᶠ[𝓝 0] fun t => inner ℝ ((N ∘ Y) t) (V t) := by
    filter_upwards [he, hb.eventually_nhds] with t ht hnear
    exact (outer_tangent ht.1 hnear ht.2).symm
  have hzero := ((hn.inner ℝ ha).congr_of_eventuallyEq hz).unique
    (hasDerivAt_const (0:ℝ) (0:ℝ))
  simp only [Function.comp_apply] at hzero
  rw [real_inner_comm (V 0) (D (V 0))] at hzero
  linarith only [hzero]

theorem contact_gap_second {v a : X} (hy : y + u = R • n)
    (ha : inner ℝ n a = -inner ℝ v (D v)) :
    -(inner ℝ (y+u) a + inner ℝ v v) = q (bend D R) v := by
  change _ = inner ℝ v (R • D v - v)
  rw [hy,real_inner_smul_left,ha,inner_sub_right,real_inner_smul_right]
  ring

theorem gap_stationary {Y : ℝ → X} {v : X} {t : ℝ}
    (he : ∀ y ∈ K, ‖y + u‖ ≤ R) (ht : ‖Y t + u‖ = R)
    (hm : ∀ᶠ s in 𝓝 t, Y s ∈ K) (hv : HasDerivAt Y v t) :
    -inner ℝ (Y t + u) v = 0 := by
  have hmin : IsLocalMin (fun s => ballGap R u (Y s)) t := by
    change ∀ᶠ s in 𝓝 t, ballGap R u (Y t) ≤ ballGap R u (Y s)
    filter_upwards [hm] with s hs
    unfold ballGap
    rw [ht]
    linarith only [pow_le_pow_left₀ (norm_nonneg (Y s + u)) (he _ hs) 2]
  exact hmin.hasDerivAt_eq_zero (ballGap_first R u hv)

/-- A boundary segment in local tangent coordinates. For the three positive
orders that enter the upper estimate we state the uniform jet bounds.
No estimate on the gap, nor any bound on its second derivative, is input. -/
def ChordPath (K : Set X) (N : X → X) (y z : X) (B : ℝ) : Prop :=
  ∃ Y V A J L : ℝ → X, Y 0 = y ∧ Y 1 = z ∧ V 0 = P (N y) (z-y) ∧
    (∀ᶠ t in 𝓝 (0:ℝ), Outer K (Y t) (N (Y t)) ∧ HasDerivAt Y (V t) t) ∧
    (∀ᶠ t in 𝓝 (1:ℝ), Y t ∈ K) ∧
    ∀ t ∈ Icc (0:ℝ) 1, Y t ∈ K ∧ HasDerivAt Y (V t) t ∧
      HasDerivAt V (A t) t ∧ HasDerivAt A (J t) t ∧ HasDerivAt J (L t) t ∧
      ‖V t‖ ≤ B * ‖z-y‖ ∧ ‖J t‖ ≤ B * ‖z-y‖^3 ∧ ‖L t‖ ≤ B * ‖z-y‖^4

theorem short_chord_fourth (hp : ChordPath K N y z B)
    (hD : HasFDerivWithinAt N D (skin K) y)
    (he : ∀ x ∈ K, ‖x+u‖ ≤ R) (hy : y + u = R • N y)
    (hy' : ‖y+u‖ = R) (hz : ‖z+u‖ = R) (hR : R ≤ H) :
    12 * q (bend D R) (P (N y) (z-y)) ≤ (H*B + 4*B^2) * ‖z-y‖^4 := by
  obtain ⟨Y,V,A,J,L,h0,h1,hv,hnear,hend,hall⟩ := hp
  have hstart := hall 0 (left_mem_Icc.mpr zero_le_one)
  have hfinish := hall 1 (right_mem_Icc.mpr zero_le_one)
  have hacc := tangent_accel (D := D) (by rwa [h0]) hnear hstart.2.2.1
  rw [h0] at hacc
  have hval := contact_gap_second hy hacc
  have hn0 : ‖Y 0 + u‖ = R := by rwa [h0]
  have hn1 : ‖Y 1 + u‖ = R := by rwa [h1]
  rw [← hv, ← hval, ← h0]
  apply LiMath.Analysis.double_zero_fourth
    (f := fun t => ballGap R u (Y t))
    (d := fun t => -inner ℝ (Y t + u) (V t))
    (a := fun t => -(inner ℝ (Y t + u) (A t) + inner ℝ (V t) (V t)))
    (b := fun t => -(inner ℝ (Y t + u) (J t) + 3 * inner ℝ (V t) (A t)))
    (c := fun t => -(inner ℝ (Y t + u) (L t) + 4 * inner ℝ (V t) (J t) + 3 * ‖A t‖^2))
  · simp [ballGap, hn0]
  · simp [ballGap, hn1]
  · exact gap_stationary he hn0 (hnear.mono fun _ h => h.1.1) hstart.2.1
  · exact gap_stationary he hn1 hend hfinish.2.1
  · exact fun t ht => ballGap_first R u (hall t ht).2.1
  · exact fun t ht => ballGap_second u (hall t ht).2.1 (hall t ht).2.2.1 rfl
  · intro t ht
    obtain ⟨_,h,h',h'',_⟩ := hall t ht
    exact ballGap_third u h h' h''
  · intro t ht
    obtain ⟨_,h,h',h'',h''',_⟩ := hall t ht
    exact ballGap_fourth u h h' h'' h'''
  · intro t ht
    obtain ⟨hm,_,_,_,_,hV,hJ,hL⟩ := hall t ht
    rw [h0]
    exact ballGap_fourth_bound ((he _ hm).trans hR) hV hJ hL

/-- A containing sphere bounds the shape operator from below on the tangent space. -/
theorem bend_nonneg (hD : HasFDerivWithinAt N D (skin K) y)
    (harc : ∀ v, inner ℝ (N y) v = 0 → Arc K N y v)
    (he : ∀ x ∈ K, ‖x+u‖ ≤ R) (hy : y + u = R • N y)
    (hy' : ‖y+u‖ = R) (v : X) (hv : inner ℝ (N y) v = 0) :
    0 ≤ q (bend D R) v := by
  obtain ⟨Y,V,a,h0,hv0,ha,hnear⟩ := harc v hv
  have hacc := tangent_accel (D := D) (by rwa [h0]) hnear ha
  rw [h0,hv0] at hacc
  have hmin : IsLocalMax (fun t => -ballGap R u (Y t)) 0 := by
    change ∀ᶠ t in 𝓝 (0:ℝ), -ballGap R u (Y t) ≤ -ballGap R u (Y 0)
    filter_upwards [hnear] with t ht
    unfold ballGap
    rw [h0,hy']
    linarith only [pow_le_pow_left₀ (norm_nonneg (Y t + u)) (he _ ht.1.1) 2]
  have hfirst : ∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt (fun s => -ballGap R u (Y s))
      (- -inner ℝ (Y t + u) (V t)) t := by
    filter_upwards [hnear] with t ht
    exact (ballGap_first R u ht.2).neg
  have hd := (ballGap_second u hnear.self_of_nhds.2 ha rfl).neg
  have h := peak_second hmin hfirst hd
  rw [h0,hv0,contact_gap_second hy hacc] at h
  exact neg_nonpos.mp h

end Crossing.Contact
end
