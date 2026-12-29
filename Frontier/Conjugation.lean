module

public import LiMath.Geometry.StressMetric
public import Mathlib.LinearAlgebra.Determinant

@[expose] public section

/-! Change to the metric square-root frame in §5, with explicit inverses. -/
noncomputable section
namespace Crossing.MetricOT
open LiMath.Geometry.StressMetric
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {S R A G H U : Module.End ℝ X}

theorem inverse_symmetric (hs : S.IsSymmetric) (hsr : S * R = 1) :
    R.IsSymmetric := by
  intro x y
  have e (z : X) : S (R z) = z := DFunLike.congr_fun hsr z
  simpa only [e] using (hs (R x) (R y)).symm

theorem conjugate_mul (hrs : R * S = 1) (A D : Module.End ℝ X) :
    S * (A * D) * R = (S * A * R) * (S * D * R) := by
  simp only [mul_assoc]
  rw [← mul_assoc R S, hrs, one_mul]

theorem conjugate_det (hrs : R * S = 1) (A : Module.End ℝ X) :
    LinearMap.det (S * A * R) = LinearMap.det A := by
  have h : LinearMap.det R * LinearMap.det S = 1 := by rw [← map_mul, hrs, map_one]
  rw [map_mul, map_mul, mul_comm _ (LinearMap.det R), ← mul_assoc, h, one_mul]

theorem conjugate_forward (hs : S.IsSymmetric) (hsr : S * R = 1)
    (hG : S * S = G) (hh : H.IsSymmetric) (hp : ∀ x, 0 ≤ inner ℝ x (H x)) :
    S * (H * G) * R = S * H * S ∧ (S * (H * G) * R).IsSymmetric ∧
    ∀ x, 0 ≤ inner ℝ ((S * (H * G) * R) x) x := by
  have he : S * (H * G) * R = S * H * S := by
    rw [← hG, mul_assoc S (H * _), mul_assoc H, mul_assoc S S, hsr, mul_one, mul_assoc]
  refine ⟨he, conjugate_symmetric hs hG hsr hh, ?_⟩
  intro x
  rw [he, Module.End.mul_apply, Module.End.mul_apply, hs, real_inner_comm]
  exact hp (S x)

variable [FiniteDimensional ℝ X]

theorem recover_inverse (hrs : R * S = 1) (hsr : S * R = 1)
    (hG : S * S = G) (hU : U * A = G) (hd : LinearMap.det A = 1) :
    ∃ N : Module.End ℝ X, N * A = 1 ∧ A * N = 1 ∧
      G * N = U ∧ S * N * R = R * U * R ∧ LinearMap.det N = 1 := by
  let N := R * R * U
  have hna : N * A = 1 := by
    unfold N
    rw [mul_assoc, hU, ← hG, mul_assoc R, ← mul_assoc R S, hrs, one_mul, hrs]
  have hu : IsUnit A := (LinearMap.isUnit_iff_isUnit_det A).mpr (by rw [hd]; exact isUnit_one)
  have han : A * N = 1 := hu.mul_right_cancel (by rw [mul_assoc, hna, mul_one, one_mul])
  refine ⟨N, hna, han, ?_, ?_, ?_⟩
  · rw [← hU, mul_assoc, han, mul_one]
  · unfold N
    rw [← mul_assoc S, ← mul_assoc S, hsr, one_mul]
  · have h := congrArg LinearMap.det hna
    simpa only [map_mul, map_one, hd, mul_one] using h

end Crossing.MetricOT

