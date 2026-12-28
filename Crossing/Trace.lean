import Crossing.Spectral

/-! R22 §5. Finite matrix traces with entries in arbitrary coordinates.
Only M is supplied in spectral form. L may have off-diagonal entries in its eigenframe.
Here b is the lower barrier and c = f + a - tr L. -/
noncomputable section
namespace Crossing.Entry
open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
abbrev Mat (ι : Type*) := ι → ι → ℝ
def eye : Mat ι := fun i j => if i = j then 1 else 0
def tr (A : Mat ι) := ∑ i, A i i
def mul (A B : Mat ι) : Mat ι := fun i j => ∑ k, A i k * B k j
def subI (A : Mat ι) : Mat ι := fun i j => A i j - eye i j
def shift (A : Mat ι) (c : ℝ) : Mat ι := fun i j => A i j + c * eye i j
def quad (A : Mat ι) (v : ι → ℝ) := ∑ i, ∑ j, A i j * (v j * v i)
def spec (U : Mat ι) (w : ι → ℝ) : Mat ι :=
  fun i j => ∑ k, w k * (U k i * U k j)

structure Frame (U : Mat ι) : Prop where
  orth : ∀ k l, (∑ j, U k j * U l j) = eye k l
  complete : ∀ i j, (∑ k, U k i * U k j) = eye i j

variable {U : Mat ι}

theorem spectral_inverse (hU : Frame U) (w : ι → ℝ) (hw : ∀ k, 0 < w k) :
    mul (spec U w) (spec U (fun k => (w k)⁻¹)) = eye := by
  funext i j
  unfold mul spec
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm, ← hU.complete i j]
  refine sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm]
  calc
    _ = ∑ l, (w l * (w k)⁻¹ * U l i * U k j) * (∑ r, U k r * U l r) := by
      simp only [Finset.mul_sum]
      exact sum_congr rfl fun l _ => sum_congr rfl fun r _ => by ring
    _ = _ := by
      simp [hU.orth, eye, mul_ite, (hw k).ne']

theorem trace_spec (hU : Frame U) (w : ι → ℝ) :
    tr (spec U w) = ∑ k, w k := by
  unfold tr spec
  rw [Finset.sum_comm]
  simp [← Finset.mul_sum, hU.orth, eye]

theorem quad_shift (hU : Frame U) (A : Mat ι) (c : ℝ) (k : ι) :
    quad (shift A c) (U k) = quad A (U k) + c := by
  simp only [quad, shift, add_mul, Finset.sum_add_distrib]
  congr 1
  simp [eye, mul_ite, ite_mul, ← Finset.mul_sum, hU.orth]

theorem pair_spec (hU : Frame U) (A : Mat ι) (w : ι → ℝ) :
    tr (mul A (subI (spec U w))) = ∑ k, quad A (U k) * (w k - 1) := by
  unfold tr mul subI spec
  simp only [← hU.complete, ← Finset.sum_sub_distrib, Finset.mul_sum]
  rw [show (∑ k, quad A (U k) * (w k - 1)) =
        ∑ i, ∑ j, ∑ k, A i j * (w k * (U k j * U k i) - U k j * U k i) by
    simp only [quad, Finset.sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => by ring]

/-- Matrix cancellation in the symmetrized coordinates, with a verified
right inverse and both nonnegative trace deficits. -/
theorem transport_trace (hU : Frame U) (w : ι → ℝ) (L : Mat ι) (b c : ℝ)
    (hw : ∀ k, 0 < w k) (hp : ∏ k, w k = 1)
    (hL : ∀ v : ι → ℝ, b * (∑ i, v i * v i) ≤ quad L v)
    (hb : 0 ≤ b) (hc : 0 ≤ b + c) :
    let M := spec U w
    let N := spec U (fun k => (w k)⁻¹)
    mul M N = eye ∧ 0 ≤ b * (tr N - Fintype.card ι) ∧
    0 ≤ (b + c) * (tr M - Fintype.card ι) ∧
    b * (tr N - Fintype.card ι) + (b + c) * (tr M - Fintype.card ι) ≤
      tr (mul L (subI N)) + tr (mul (shift L c) (subI M)) := by
  dsimp only
  refine ⟨spectral_inverse hU w hw, ?_⟩
  have hd : ∀ k ∈ (univ : Finset ι), b ≤ quad L (U k) := by
    intro k _
    simpa [hU.orth, eye] using hL (U k)
  rw [trace_spec hU, trace_spec hU, pair_spec hU, pair_spec hU, ← Finset.sum_add_distrib]
  simpa only [card_univ, quad_shift hU] using
    spectral_comparison univ w (fun k => quad L (U k)) b c
      (fun k _ => hw k) hp hd hb hc

end Crossing.Entry

