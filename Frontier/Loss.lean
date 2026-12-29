module

public import Frontier.Conjugation
public import Frontier.Rayleigh

@[expose] public section

/-! Pointwise comparison in the original coordinates. No commutation of
the stress with the derivative or simultaneous diagonalization is used. -/
open LiMath.Geometry.StressMetric LiMath.Geometry.Transport27
noncomputable section
namespace Crossing.MetricOT
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {S R M N G L : Module.End ℝ X} {b c : ℝ}

def loss (M N L : Module.End ℝ X) (c : ℝ) : ℝ :=
  LinearMap.trace ℝ X (L * (N - 1)) +
    LinearMap.trace ℝ X ((L + c • (1 : Module.End ℝ X)) * (M - 1))

theorem trace_change (hrs : R * S = 1) (A : Module.End ℝ X) :
    LinearMap.trace ℝ X (S * A * R) = LinearMap.trace ℝ X A := by
  rw [LinearMap.trace_mul_cycle, hrs, one_mul]

theorem loss_change (hrs : R * S = 1) (hsr : S * R = 1) (M N L : Module.End ℝ X)
    (c : ℝ) : loss (S * M * R) (S * N * R) (S * L * R) c = loss M N L c := by
  have f (A : Module.End ℝ X) : S * (A - 1) * R = S * A * R - 1 := by
    rw [mul_sub, mul_one, sub_mul, hsr]
  have g : S * (L + c • (1 : Module.End ℝ X)) * R = S * L * R +
      c • (1 : Module.End ℝ X) := by
    rw [mul_add, mul_smul_comm, mul_one, add_mul, smul_mul_assoc, hsr]
  unfold loss
  rw [← f, ← g, ← f, ← conjugate_mul hrs, ← conjugate_mul hrs, trace_change hrs,
    trace_change hrs]

structure TraceBounds (M N L : Module.End ℝ X) (b c : ℝ) : Prop where
  inverse : 0 ≤ b * (LinearMap.trace ℝ X N - Module.finrank ℝ X)
  forward : 0 ≤ (b+c) * (LinearMap.trace ℝ X M - Module.finrank ℝ X)
  combined : b * (LinearMap.trace ℝ X N - Module.finrank ℝ X) +
      (b+c) * (LinearMap.trace ℝ X M - Module.finrank ℝ X) ≤ loss M N L c
  rigid : loss M N L c = 0 ↔ M = 1

def Remainder {ι : Type*} [Fintype ι] (w q : ι → ℝ) (b c value : ℝ) : Prop :=
  ∃ d : ι → ℝ, (∀ i, 0 ≤ d i) ∧ (∀ i, d i = q i - b) ∧
    value = (∑ i, d i * (w i - 1)^2 / w i) +
      b * (∑ i, ((w i)⁻¹ - 1)) + (b+c) * (∑ i, (w i - 1)) ∧
    (∑ i, d i * (w i - 1)^2 / w i) +
      b * (∑ i, defect ((w i)⁻¹)) + (b+c) * (∑ i, defect (w i)) ≤ value

variable [FiniteDimensional ℝ X]

/-- Transport27 supplies the exact decomposition, quantitative remainder,
and equality criterion. Convert equality of all eigenvalues back to M = I. -/
theorem compare_frame {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ X) (w : ι → ℝ)
    (hs : S.IsSymmetric) (hsr : S * R = 1) (hrs : R * S = 1) (hg : S * S = G)
    (he : ∀ i, (S * M * R) (e i) = w i • e i) (hn : N * M = 1)
    (hw : ∀ i, 0 < w i) (hprod : (∏ i, w i) = 1)
    (hl : Lower G L b) (hb : 0 < b) (hc : 0 ≤ b+c) :
    TraceBounds M N L b c ∧ Remainder w (fun i => inner ℝ (e i) ((S * L * R) (e i))) b c (loss M N L c) := by
  have hhat : S * N * R * (S * M * R) = 1 := by
    rw [← conjugate_mul hrs, hn, mul_one, hsr]
  have hl' := conjugate_lower hl hs hg hsr
  have h := rayleigh e w he hhat hw hprod hl' hb.le hc
  change _ ∧ _ ∧ _ ≤ loss (S * M * R) (S * N * R) (S * L * R) c at h
  rw [trace_change hrs, trace_change hrs, loss_change hrs hsr] at h
  obtain ⟨d, hd, hd', hdiss⟩ := rayleigh_loss e w he hhat hw hprod hl' c
  change loss (S * M * R) (S * N * R) (S * L * R) c = _ at hdiss
  rw [loss_change hrs hsr] at hdiss
  refine ⟨⟨h.1, h.2.1, h.2.2, ?_⟩, d, hd, hd',
    hdiss.trans (decompose d w b (b+c) hw), ?_⟩
  · constructor
    · intro hz
      have hw1 := (zero_iff d w b (b+c) hw hprod hd hb hc).mp (hdiss.symm.trans hz)
      have ha : S * M * R = 1 := by
        apply e.toBasis.ext
        intro i
        change (S * M * R) (e i) = e i
        rw [he, hw1, one_smul]
      calc
        M = R * (S * M * R) * S := by rw [← mul_assoc, ← mul_assoc, hrs, one_mul, mul_assoc, hrs, mul_one]
        _ = 1 := by rw [ha, mul_one, hrs]
    · intro hm
      have hn' : N = 1 := by simpa [hm] using hn
      simp [loss, hm, hn']
  · exact (lower d w b (b+c) hw hprod hb.le hc).trans_eq hdiss.symm

end Crossing.MetricOT

