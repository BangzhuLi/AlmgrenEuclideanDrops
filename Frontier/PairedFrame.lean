import Frontier.PairedDerivative

/-! The square-root frame and both actual paired derivatives. -/
open Set Filter MeasureTheory MeasureTheory.Measure
open scoped Topology NNReal
noncomputable section
namespace Crossing.Contact
open Crossing.Alex Crossing.Jacobian Crossing.MetricOT
variable {n : ℕ} {K E : Set (Model.X n)} {u p T : Model.X n → Model.X n}
    {L C : ℝ≥0} {φ : Model.X n → ℝ} {H U : Model.X n → Model.X n →L[ℝ] Model.X n}


/-- Positive symmetry in a common square-root frame. The inverse is
the actual derivative of the composed map, not a fresh matrix. -/
def PairedFrameAt (p T : Model.X n → Model.X n) (φ : Model.X n → ℝ)
    (H U : Model.X n → Model.X n →L[ℝ] Model.X n) (x : Model.X n) : Prop :=
  let G := (fderiv ℝ p x).toLinearMap
  let M := (H (p x)).toLinearMap * G
  let N := (fderiv ℝ T (p x)).toLinearMap * (U (gradient φ (p x))).toLinearMap
  ∃ S R : Module.End ℝ (Model.X n),
    S.IsSymmetric ∧ (∀ v, v ≠ 0 → 0 < inner ℝ (S v) v) ∧ S * S = G ∧
    S * R = 1 ∧ R * S = 1 ∧
    (S * M * R).IsSymmetric ∧ (S * N * R).IsSymmetric ∧
    (∀ v, v ≠ 0 → 0 < inner ℝ ((S * M * R) v) v) ∧
    (∀ v, v ≠ 0 → 0 < inner ℝ ((S * N * R) v) v)

theorem paired_frame_at {x : Model.X n}
    (hd : PairedDerivativeAt p T φ H U x)
    (hs : (fderiv ℝ p x).toLinearMap.IsSymmetric)
    (hpos : ∀ v, v ≠ 0 → 0 < inner ℝ (fderiv ℝ p x v) v)
    (hh : HessianAt φ (H (p x)) (p x))
    (hj : (U (gradient φ (p x))).comp ((H (p x)).comp (fderiv ℝ p x)) = fderiv ℝ p x) :
    PairedFrameAt p T φ H U x := by
  let G := (fderiv ℝ p x).toLinearMap
  let A := (H (p x)).toLinearMap
  let B := (U (gradient φ (p x))).toLinearMap
  let M := A * G
  let N := (fderiv ℝ T (p x)).toLinearMap * B
  obtain ⟨_,_,_,_,_,hNM,hdet,_⟩ := hd
  have sp : SpectralPair G A B := spectral_pair hs hpos hh.2.2.2.1 hh.2.2.1 hdet
    (congrArg ContinuousLinearMap.toLinearMap hj)
  obtain ⟨S,R,P,_,_,hS,hSp,hSS,hSR,hRS,_,_,hMP,_,_,_,_,h1,h2,h3,h4,_⟩ := sp
  have hnm : N * M = 1 := congrArg ContinuousLinearMap.toLinearMap hNM
  have hmp : M * P = 1 := hMP
  have heq : N = P := by
    calc
      N = N * (M * P) := by rw [hmp,mul_one]
      _ = P := by rw [← mul_assoc,hnm,one_mul]
  subst P
  exact ⟨S,R,hS,hSp,hSS,hSR,hRS,h1,h2,h3,h4⟩

end Crossing.Contact
end
