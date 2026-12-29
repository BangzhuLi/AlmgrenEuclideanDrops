module

public import Mathlib.Analysis.Calculus.FDeriv.Basic

@[expose] public section

/-! A fixed directional derivative and the differentiated forcing term. -/
noncomputable section
namespace Crossing.Contact

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

def graphColumn (V : X → Y) (e : X) (x : X) : Y := fderiv ℝ V x e

def linearGraphRhs (A : X → ((X →L[ℝ] X) →L[ℝ] ℝ)) (V : X → X)
    (f : X → ℝ) (e x : X) : ℝ :=
  fderiv ℝ f x e - fderiv ℝ A x e (fderiv ℝ V x)

end Crossing.Contact
end
