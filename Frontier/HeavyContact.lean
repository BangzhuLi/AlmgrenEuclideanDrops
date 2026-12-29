module

public import Frontier.BoundaryEnvelope

@[expose] public section

/-! Short optimal representations on a common sphere and their chord identities. -/
open Set
namespace Crossing.Contact

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  {K : Set X} {x v p q ν : X} {R c : ℝ}

/-- The radial vector at p determines the exact normal component of
every chord on the sphere centred at -v. -/
theorem contact_chord_identity (hp : p + v = R • ν) (he : ‖p + v‖ = ‖q + v‖) :
    2 * R * inner ℝ ν (q-p) = -(‖q-p‖^2) := by
  have hh : ‖(p+v) + (q-p)‖^2 = ‖p+v‖^2 := by
    rw [show p+v+(q-p) = q+v by abel, he]
  rw [norm_add_sq_real, hp, real_inner_smul_left] at hh
  linarith only [hh]

/-- The radius bound requires the quadratic support estimate only at
one contact, tested against a single distinct contact. -/
theorem radius_le_of_contact_chord (hR : 0 < R) (hc : 0 < c) (hne : p ≠ q)
    (hs : c * ‖q-p‖^2 ≤ inner ℝ ν (p-q))
    (he : 2 * R * inner ℝ ν (q-p) = -(‖q-p‖^2)) :
    R ≤ 1 / (2*c) := by
  rw [← neg_sub q p, inner_neg_right] at hs
  have h := mul_le_mul_of_nonneg_left hs (mul_pos (by norm_num : (0:ℝ) < 2) hR).le
  apply (le_div_iff₀ (mul_pos (by norm_num : (0:ℝ) < 2) hc)).mpr
  apply le_of_mul_le_mul_right _ (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne.symm)))
  linarith only [h,he]

variable [FiniteDimensional ℝ X] [Nontrivial X]

/-- Any given support yields a single optimal family of at most n+1
boundary contacts. One has weight at least 1/(n+1) and a distinct partner.
All chord identities refer to this same family and radius. -/
theorem heavy_contact (hk : IsCompact K) (hc : Convex ℝ K) (hi : x ∈ interior K)
    (hv : ∀ y ∈ K, envelope K x + inner ℝ v (y-x) ≤ envelope K y) :
    let r := radius (envelope K) (fun _ => v) x
    0 < r ∧ (∀ y ∈ K, ‖y+v‖ ≤ r) ∧
    ∃ (k : ℕ) (w : Fin (k+1) → ℝ) (p ν : Fin (k+1) → X),
      k ≤ Module.finrank ℝ X ∧ (∀ i, 0 < w i) ∧ (∑ i, w i = 1) ∧
      (∀ i, p i ∈ frontier K) ∧ (∑ i, w i • p i) = x ∧
      (∑ i, w i * obstacle (p i)) = envelope K x ∧ AffineIndependent ℝ p ∧
      (∀ i, envelope K x + inner ℝ v (p i - x) = obstacle (p i)) ∧
      (∀ i, Outer K (p i) (ν i)) ∧ (∀ i, p i + v = r • ν i) ∧
      (∀ i, ‖p i + v‖ = r) ∧
      (∀ i j, 2 * r * inner ℝ (ν i) (p j-p i) = -(‖p j-p i‖^2)) ∧
      ∃ i j, 1 / ((Module.finrank ℝ X : ℝ) + 1) ≤ w i ∧ p i ≠ p j := by
  intro r
  obtain ⟨k,w,p,hsize,hw,h1,hfront,hbar,hval,hind⟩ := short_boundary_minimum hk hc hi
  have hx := interior_subset hi
  have hp (i : Fin (k+1)) := hk.isClosed.frontier_subset (hfront i)
  have hr : 0 < r := by
    apply Real.sqrt_pos.mpr
    have hgap := envelope_strict hk hc hi
    change envelope K x < -(‖x‖^2)/2 at hgap
    linarith only [hgap, sq_nonneg ‖x + v‖]
  let u : X → X := fun _ => v
  let A : X → ℝ := fun y => envelope K x + inner ℝ v (y-x)
  have hA : A x = envelope K x := by simp [A]
  have hs : Supports A u K := by
    intro y _ z _
    simp only [A,u,inner_sub_right]
    exact le_of_eq (by ring)
  have hobs : ∀ y ∈ K, A y ≤ -(‖y‖^2)/2 :=
    fun y hy => (hv y hy).trans (envelope_le hk y hy)
  have hva : A x + ∑ i, w i * (‖p i‖^2/2) = 0 := by
    simp only [obstacle, neg_div, mul_neg, Finset.sum_neg_distrib] at hval
    linarith only [hval,hA]
  have he (i : Fin (k+1)) :=
    contacts_equal hs hobs hx w p hw h1 hp hbar hva i
  have hrad : radius A u x = r := by
    unfold r radius
    rw [hA]
  let ν := fun i => r⁻¹ • (p i + v)
  have hn (i : Fin (k+1)) : Outer K (p i) (ν i) := by
    have hz := radial_outer hs hobs hx (hp i) (he i) (hrad.symm ▸ hr)
    rw [hrad] at hz
    exact hz
  have hpr (i : Fin (k+1)) : p i + v = r • ν i :=
    (smul_inv_smul₀ hr.ne' _).symm
  have hnorm (i : Fin (k+1)) : ‖p i + v‖ = r := by
    rw [hpr, norm_smul, Real.norm_of_nonneg hr.le, (hn i).2.1, mul_one]
  refine ⟨hr, enclosed (u := u) (envelope_le hk) hv hx, k,w,p,ν,hsize,hw,h1,hfront,
    hbar,hval,hind,?_,hn,hpr,hnorm,fun i j =>
      contact_chord_identity (hpr i) ((hnorm i).trans (hnorm j).symm),?_⟩
  · intro i
    have hz := he i
    simp only [slack,hA,u] at hz
    unfold obstacle
    linarith only [hz]
  · obtain ⟨i, _, hmax⟩ := Finset.exists_max_image Finset.univ w Finset.univ_nonempty
    have hb : 1 ≤ ((k:ℝ) + 1) * w i := by
      have h := Finset.sum_le_sum (s := Finset.univ) (fun j hj => hmax j hj)
      simpa only [h1,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
        Nat.cast_add,Nat.cast_one] using h
    have hbig : 1 / ((Module.finrank ℝ X : ℝ) + 1) ≤ w i := by
      apply (div_le_iff₀ (by positivity : 0 < (Module.finrank ℝ X : ℝ) + 1)).mpr
      rw [mul_comm]
      exact hb.trans (mul_le_mul_of_nonneg_right
        (add_le_add_left (Nat.cast_le.mpr hsize) _) (hw i).le)
    have hd : ∃ j, p i ≠ p j := by
      by_contra! h
      have hsame (j) : p j = p i := (h j).symm
      have hix : p i = x := by
        simpa only [hsame, ← Finset.sum_smul, h1, one_smul] using hbar
      exact (hfront i).2 (hix.symm ▸ hi)
    obtain ⟨j,hd⟩ := hd
    exact ⟨i,j,hbig,hd⟩

/-- A uniform quadratic lower bound on the support gap gives the same
upper radius bound at every interior point and for every supporting slope. -/
theorem envelope_radius_le (hk : IsCompact K) (hc : Convex ℝ K) (hi : x ∈ interior K)
    (hv : ∀ y ∈ K, envelope K x + inner ℝ v (y-x) ≤ envelope K y) (hc₀ : 0 < c)
    (hu : ∀ p n, Outer K p n → ∀ y ∈ K, c * ‖y-p‖^2 ≤ inner ℝ n (p-y)) :
    radius (envelope K) (fun _ => v) x ≤ 1 / (2*c) := by
  obtain ⟨hr,_,k,w,p,ν,_,_,_,_,_,_,_,_,hn,_,_,he,i,j,_,hij⟩ := heavy_contact hk hc hi hv
  exact radius_le_of_contact_chord hr hc₀ hij (hu _ _ (hn i) _ (hn j).1) (he i j)

end Crossing.Contact
