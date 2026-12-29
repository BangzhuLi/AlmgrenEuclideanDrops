module

public import Frontier.SphereGap
public import Frontier.Envelope

@[expose] public section

/-! Upper test obtained by moving a contact and transferring its weight.
The replacement need not be optimal. -/
open Set
noncomputable section
namespace Crossing.Contact
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] {K : Set X} {x v : X} {ι : Type*} [Fintype ι]

theorem moving_pair (hk : IsCompact K) (hc : Convex ℝ K)
    (w : ι → ℝ) (p : ι → X) (hw : ∀ k, 0 < w k) (hm : ∑ k, w k = 1)
    (hp : ∀ k, p k ∈ K) (hbar : ∑ k, w k • p k = x)
    (he : ∀ k, envelope K x + inner ℝ v (p k - x) = obstacle (p k))
    (i j : ι) (hij : i ≠ j)
    {a : ℝ} (ha : 0 ≤ a) (hb : a ≤ w i + w j) {y : X} (hy : y ∈ K) :
    let z := x + (a • (y-p j) - w i • (p i - p j))
    envelope K z ≤ envelope K x + inner ℝ v (z-x) +
      a * (obstacle y - (envelope K x + inner ℝ v (y-x))) := by
  classical
  intro z
  let u := fun k => if k = i then a else if k = j then w i + w j - a else w k
  let q := fun k => if k = i then y else p k
  have hu (k) : 0 ≤ u k := by
    by_cases h : k = i
    · simp only [u, ite_eq_left h, ha]
    by_cases h' : k = j
    · simpa only [u, ite_eq_right h, ite_eq_left h'] using sub_nonneg.mpr hb
    simpa only [u, ite_eq_right h, ite_eq_right h'] using (hw k).le
  have hq (k) : q k ∈ K := by
    by_cases h : k = i
    · simpa only [q, ite_eq_left h] using hy
    simpa only [q, ite_eq_right h] using hp k
  let S := (Finset.univ.erase i).erase j
  have split_real (f : ι → ℝ) :
      ∑ k, f k = f i + (f j + ∑ k ∈ S, f k) := by
    rw [← Finset.add_sum_erase _ f (Finset.mem_univ i),
      ← Finset.add_sum_erase _ f (show j ∈ Finset.univ.erase i by simp [hij.symm])]
  have split_pair (f : ι → X) :
      ∑ k, f k = f i + (f j + ∑ k ∈ S, f k) := by
    rw [← Finset.add_sum_erase _ f (Finset.mem_univ i),
      ← Finset.add_sum_erase _ f (show j ∈ Finset.univ.erase i by simp [hij.symm])]
  have rest (k) (h : k ∈ S) : u k = w k ∧ q k = p k := by
    obtain ⟨hj,hi⟩ := Finset.mem_erase.mp h
    simp only [u, q, ite_eq_right (Finset.mem_erase.mp hi).1, ite_eq_right hj, and_self]
  have u_i : u i = a := by simp [u]
  have u_j : u j = w i + w j - a := by simp [u, hij.symm]
  have q_i : q i = y := by simp [q]
  have q_j : q j = p j := by simp [q, hij.symm]
  have um : ∑ k, u k = 1 := by
    have h : ∑ k ∈ S, u k = ∑ k ∈ S, w k :=
      Finset.sum_congr rfl fun k hk' => (rest k hk').1
    rw [split_real u, h, ← hm, split_real w]
    rw [u_i, u_j]
    ring
  have uq : ∑ k, u k • q k = z := by
    have h : ∑ k ∈ S, u k • q k = ∑ k ∈ S, w k • p k := by
      apply Finset.sum_congr rfl
      intro k hk'
      rw [(rest k hk').1, (rest k hk').2]
    dsimp only [z]
    rw [split_pair (fun k => u k • q k), h, ← hbar, split_pair (fun k => w k • p k)]
    rw [u_i, q_i, u_j, q_j, sub_smul, add_smul, smul_sub, smul_sub]
    abel
  let L := fun b => envelope K x + inner ℝ v (b-x)
  have affine : ∑ k, u k * L (q k) = L z := by
    simp only [L, inner_sub_right, mul_add, mul_sub, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, ← Finset.sum_mul, um, one_mul]
    rw [← uq, inner_sum]
    simp only [real_inner_smul_right]
  have diff : (∑ k, u k * obstacle (q k)) - ∑ k, u k * L (q k) =
      a * (obstacle y - L y) := by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
    · simp only [u, q, ite_eq_left rfl, mul_sub]
    · intro k _ h
      have heq : L (q k) = obstacle (q k) := by simpa only [q, ite_eq_right h] using he k
      rw [heq, sub_self]
    · simp
  have hj := (envelope_convex hk hc).map_sum_le (w := u) (p := q)
    (fun k _ => hu k) um (fun k _ => hq k)
  rw [uq] at hj
  simp only [smul_eq_mul] at hj
  refine hj.trans ((Finset.sum_le_sum fun k _ =>
    mul_le_mul_of_nonneg_left (show envelope K (q k) ≤ obstacle (q k) from
      envelope_le hk _ (hq k)) (hu k)).trans ?_)
  change _ ≤ L z + a * (obstacle y - L y)
  rw [affine] at diff
  exact le_of_eq (by rw [← diff]; abel)

end Crossing.Contact
end
