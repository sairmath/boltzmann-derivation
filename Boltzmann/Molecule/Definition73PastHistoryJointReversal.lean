module

public import Boltzmann.Molecule.Definition73LiveLineJointReversal

/-!
# Joint local reversal with the entire past history retained

An exact local joint reversal can be lifted through any genuine s-finite
past-history kernel. The test depends jointly on time, the previous live
state, the new live state, and the ENTIRE previous history. It need not
factor and the history kernel need not be Markov, normalized, or supported
on any assumed live-state fiber.

For each fixed previous live state, Tonelli interchanges its actual history
fiber with its actual forward transition fiber. The resulting history-
integrated test is measurably constructed and is the SAME test used in the
local reversal identity. No singular prefix law is replaced by reference
volume. Zero and infinite masses are retained.

The concrete consumers invoke the genuine C577 all-line C reversal and O
joint symmetry. C uses exactly its established positive-dimension/radius
conditions and true reverse kernel; O retains its original signed time and
works for any outer measure and real radius. No backward-history recursion,
source/cut identity or unrestricted Delta is asserted here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.PastHistoryJointReversal

open Classical MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory

noncomputable section

section General

variable {X H T : Type*} [MeasurableSpace X] [MeasurableSpace H] [MeasurableSpace T]

/-- Integrate the ENTIRE old history at the actual previous-live coordinate,
without factoring its dependence on either endpoint or the event time. -/
def pastIntegratedTest (B : Kernel X H)
    (Phi : (T × (X × X)) × H → ℝ≥0∞) (triple : T × (X × X)) : ℝ≥0∞ :=
  ∫⁻ history, Phi (triple, history) ∂B triple.2.1

/-- Genuine joint measurability of the test to which local reversal is
applied. S-finiteness belongs to the actual history kernel, not a density. -/
theorem measurable_pastIntegratedTest (B : Kernel X H) [IsSFiniteKernel B]
    {Phi : (T × (X × X)) × H → ℝ≥0∞} (hPhi : Measurable Phi) :
    Measurable (pastIntegratedTest B Phi) := by
  exact hPhi.lintegral_kernel_prod_right'
    (κ := B.comap (fun triple : T × (X × X) => triple.2.1)
      (measurable_fst.comp measurable_snd))

/-- Lift an exact local joint reversal through an arbitrary s-finite past
kernel. Only the two actual fibers are interchanged; the outer measure is
unchanged and no normalization or live-support premise is introduced. -/
theorem lintegral_pastHistory_lift
    (mu : Measure X) (forward reverse : Kernel X (T × X))
    [IsSFiniteKernel forward] [IsSFiniteKernel reverse]
    (B : Kernel X H) [IsSFiniteKernel B]
    (localReversal : ∀ Q : T × (X × X) → ℝ≥0∞, Measurable Q →
      (∫⁻ previous, ∫⁻ output, Q (output.1, (previous, output.2))
        ∂forward previous ∂mu) =
      ∫⁻ top, ∫⁻ output, Q (output.1, (output.2, top)) ∂reverse top ∂mu)
    {Phi : (T × (X × X)) × H → ℝ≥0∞} (hPhi : Measurable Phi) :
    (∫⁻ previous, ∫⁻ history, ∫⁻ output,
        Phi ((output.1, (previous, output.2)), history)
          ∂forward previous ∂B previous ∂mu) =
      ∫⁻ top, ∫⁻ output, ∫⁻ history,
        Phi ((output.1, (output.2, top)), history)
          ∂B output.2 ∂reverse top ∂mu := by
  have htest := measurable_pastIntegratedTest B hPhi
  calc
    _ = ∫⁻ previous, ∫⁻ output,
        pastIntegratedTest B Phi (output.1, (previous, output.2))
          ∂forward previous ∂mu := by
      apply lintegral_congr
      intro previous
      have hswap : Measurable (fun pair : H × (T × X) =>
          Phi ((pair.2.1, (previous, pair.2.2)), pair.1)) :=
        hPhi.comp (((measurable_fst.comp measurable_snd).prodMk
          (measurable_const.prodMk (measurable_snd.comp measurable_snd))).prodMk measurable_fst)
      exact lintegral_lintegral_swap hswap.aemeasurable
    _ = _ := localReversal (pastIntegratedTest B Phi) htest

end General

section ActualLines

open LiveLineJointReversal

variable {M : RawIncidence} {d : ℕ} {H : Type*} [MeasurableSpace H]
variable (first second : M.Line) (distinct : first ≠ second)

local notation "Lines" => Definition73LinePhaseConfiguration d M

/-- Concrete C consumer: the proven native ALL-line reversal keeps time,
both complete live configurations and the entire arbitrary past history.
No independent-history or probability hypothesis is inserted. -/
theorem lintegral_collisionLiveLine_pastHistory
    (B : Kernel Lines H) [IsSFiniteKernel B]
    (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    {Phi : (ℝ × (Lines × Lines)) × H → ℝ≥0∞} (hPhi : Measurable Phi) :
    (∫⁻ previous : Lines, ∫⁻ history, ∫⁻ output,
        Phi ((output.1, (previous, output.2)), history)
          ∂forwardLiveLineKernel first second distinct .C epsilon previous
          ∂B previous) =
      ∫⁻ top : Lines, ∫⁻ output, ∫⁻ history,
        Phi ((output.1, (output.2, top)), history)
          ∂B output.2
          ∂reverseCollisionLiveLineKernel first second distinct epsilon top := by
  letI := isSFiniteKernel_forwardLiveLineKernel (d := d) first second distinct .C epsilon
  letI := isSFiniteKernel_reverseCollisionLiveLineKernel (d := d) first second distinct epsilon
  exact lintegral_pastHistory_lift (volume : Measure Lines)
    (forwardLiveLineKernel first second distinct .C epsilon)
    (reverseCollisionLiveLineKernel first second distinct epsilon) B
    (fun Q hQ => lintegral_forwardCollisionLiveLine_eq_reverse
      first second distinct hd he (Q := Q) hQ)
    hPhi

/-- Concrete O consumer: the same past-history lift uses the actual overlap
kernel as its own adjoint and NEVER negates the stored event time. The
outer measure is arbitrary, and all real diameters remain allowed. -/
theorem lintegral_overlapLiveLine_pastHistory
    (B : Kernel Lines H) [IsSFiniteKernel B] (epsilon : ℝ) (mu : Measure Lines)
    {Phi : (ℝ × (Lines × Lines)) × H → ℝ≥0∞} (hPhi : Measurable Phi) :
    (∫⁻ previous, ∫⁻ history, ∫⁻ output,
        Phi ((output.1, (previous, output.2)), history)
          ∂forwardLiveLineKernel first second distinct .O epsilon previous
          ∂B previous ∂mu) =
      ∫⁻ top, ∫⁻ output, ∫⁻ history,
        Phi ((output.1, (output.2, top)), history)
          ∂B output.2
          ∂forwardLiveLineKernel first second distinct .O epsilon top ∂mu := by
  letI := isSFiniteKernel_forwardLiveLineKernel (d := d) first second distinct .O epsilon
  exact lintegral_pastHistory_lift mu
    (forwardLiveLineKernel first second distinct .O epsilon)
    (forwardLiveLineKernel first second distinct .O epsilon) B
    (fun Q hQ => lintegral_forwardOverlapLiveLine_joint_symmetry
      first second distinct epsilon mu (Q := Q) hQ) hPhi

end ActualLines

end

end Boltzmann.Molecule.PastHistoryJointReversal
