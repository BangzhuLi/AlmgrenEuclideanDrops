module

public import Frontier.ExtendSupport

@[expose] public section

/-!
Directional upper tests with a quadratic curvature bound imply a global
quadratic bound against every supporting vector on the interior.
-/

open Set Filter
open scoped Topology NNReal
noncomputable section

namespace Crossing.Contact

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] {K : Set X}

private theorem parabola_at_max {g d : ℝ → ℝ} {a r m B t : ℝ}
    (hd : ∀ᶠ s in 𝓝 (0 : ℝ), HasDerivAt g (d s) s)
    (ha : HasDerivAt d a 0)
    (hmax : IsLocalMax (fun s => r + m * (t+s) + B * (t+s)^2 - g s) 0) :
    2 * B ≤ a := by
  have hfirst : ∀ᶠ s in 𝓝 (0 : ℝ),
      HasDerivAt (fun z => r + m * (t+z) + B * (t+z)^2 - g z)
        (m + 2 * B * (t+s) - d s) s := by
    filter_upwards [hd] with s hds
    have ht := (hasDerivAt_id' s).const_add t
    have hh := (((ht.const_mul m).const_add r).add ((ht.fun_pow 2).const_mul B)).sub hds
    convert hh using 1
    norm_num only
    ring
  have hsecond : HasDerivAt (fun s => m + 2 * B * (t+s) - d s) (2 * B - a) 0 := by
    have ht := (hasDerivAt_id' (0:ℝ)).const_add t
    simpa only [mul_one] using (((ht.const_mul (2 * B)).const_add m).fun_sub ha)
  exact sub_nonpos.mp (peak_second hmax hfirst hsecond)

/-- No continuity of the tests as the base point or direction varies is needed.
Tilt a parabola about the supporting plane. The left endpoint is chosen just
behind the base point so that the maximum occurs in the open segment. -/
theorem quadratic_of_tests (hk : IsCompact K) (hc : Convex ℝ K) {C : ℝ≥0}
    (htest : ∀ x ∈ interior K, ∀ w : X, ∃ (g d : ℝ → ℝ) (a : ℝ),
      g 0 = envelope K x ∧
      (∀ᶠ t in 𝓝 (0:ℝ), envelope K (x + t • w) ≤ g t ∧ HasDerivAt g (d t) t) ∧
      HasDerivAt d a 0 ∧ a ≤ 2 * (C:ℝ) * ‖w‖^2) :
    ∀ x ∈ interior K, ∀ v : X,
      (∀ z ∈ K, envelope K x + inner ℝ v (z-x) ≤ envelope K z) →
      ∀ y ∈ interior K, envelope K y ≤ envelope K x + inner ℝ v (y-x) + (C:ℝ)*‖y-x‖^2 := by
  intro x hx v hv y hy
  by_contra! hbad
  let w := y - x
  let p := fun t : ℝ => x + t • w
  let m := inner ℝ v w
  let A := (C:ℝ) * ‖w‖^2
  let ε := (envelope K y - (envelope K x + m + A)) / 3
  let B := A + ε
  have hε : 0 < ε := div_pos (sub_pos.mpr hbad) (by norm_num)
  have hp : Continuous p := continuous_const.add (continuous_id.smul continuous_const)
  have hp0 : p 0 = x := by simp [p]
  have hp1 : p 1 = y := by simp [p,w]
  have he : ∀ᶠ u in 𝓝 (0:ℝ), p u ∈ interior K ∧ 0 < ε + B*u := by
    have hh : Continuous (fun t => ε + B*t) := by fun_prop
    exact (hp.continuousAt.eventually (isOpen_interior.eventually_mem (hp0.symm ▸ hx))).and
      (hh.continuousAt.eventually (Ioi_mem_nhds (by simpa using hε)))
  obtain ⟨u, hu, hpu, hs⟩ := he.exists_lt
  have hpath : MapsTo p (Icc u 1) (interior K) := by
    have hconv : Convex ℝ (p ⁻¹' interior K) := by
      have hline : p = ⇑(AffineMap.lineMap x y) := by
        funext t
        rw [AffineMap.lineMap_apply_module']
        exact add_comm _ _
      rw [hline]
      exact hc.interior.affine_preimage _
    exact hconv.ordConnected.out (show u ∈ p ⁻¹' interior K from hpu)
      (show (1:ℝ) ∈ p ⁻¹' interior K from show p 1 ∈ interior K by rwa [hp1])
  let q := fun t : ℝ => envelope K x + (m + ε)*t + B*t^2
  let H := fun t : ℝ => q t - envelope K (p t)
  have hu_neg : H u < 0 := by
    have hsup := hv _ (interior_subset hpu)
    rw [show p u - x = u • w by simp [p], real_inner_smul_right] at hsup
    change envelope K x + u * m ≤ envelope K (p u) at hsup
    unfold H q
    linarith only [hsup, mul_neg_of_neg_of_pos hu hs]
  have h1_neg : H 1 < 0 := by
    unfold H q
    rw [hp1]
    change envelope K x + m + A < envelope K y at hbad
    unfold B ε
    linarith only [hbad]
  have hcont : ContinuousOn H (Icc u 1) := by
    have hq : Continuous q := by unfold q; fun_prop
    exact hq.continuousOn.sub
      ((envelope_convex hk hc).continuousOn_interior.comp hp.continuousOn hpath)
  have hz : (0:ℝ) ∈ Icc u 1 := ⟨hu.le, zero_le_one⟩
  obtain ⟨t,ht,htmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0,hz⟩ hcont
  have ht0 : 0 ≤ H t := by
    have h := isMaxOn_iff.mp htmax 0 hz
    rwa [show H 0 = 0 by simp [H,q,hp0]] at h
  have hut : u < t := ht.1.lt_of_ne (ne_of_apply_ne H (hu_neg.trans_le ht0).ne)
  have ht1 : t < 1 := ht.2.lt_of_ne (ne_of_apply_ne H (h1_neg.trans_le ht0).ne.symm)
  obtain ⟨g,d,a,hg0,hg,ha,hb⟩ := htest (p t) (hpath ht) w
  have hmax : IsLocalMax (fun s => q (t+s) - g s) 0 := by
    have hnb : ∀ᶠ s in 𝓝 (0:ℝ), t+s ∈ Icc u 1 := by
      have hta : Continuous (fun s : ℝ => t+s) := by fun_prop
      exact hta.continuousAt.eventually (eventually_mem_set.mpr
        (Icc_mem_nhds (by simpa using hut) (by simpa using ht1)))
    change ∀ᶠ s in 𝓝 (0:ℝ), q (t+s) - g s ≤ q (t+0) - g 0
    filter_upwards [hg,hnb] with s hgs hts
    rw [add_zero,hg0]
    have hpath' : p (t+s) = p t + s • w := by simp [p,add_smul,add_assoc]
    have hle : envelope K (p (t+s)) ≤ g s := by rw [hpath']; exact hgs.1
    exact (sub_le_sub_left hle _).trans (isMaxOn_iff.mp htmax (t+s) hts)
  have hlim : 2 * B ≤ a := parabola_at_max (hg.mono fun _ h => h.2) ha hmax
  rw [mul_assoc] at hb
  change a ≤ 2 * A at hb
  unfold B at hlim
  linarith only [hlim,hb,hε]

end Crossing.Contact
end

