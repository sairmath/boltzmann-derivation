module

public import Boltzmann.Molecule.Definition73FixedTopSlotSurface
public import Boltzmann.Molecule.Definition73LiveLineJointReversal

/-!
# Reverse live collision is independent of the two-owner enumeration

Exchange the enumeration of the two distinct original owner lines, while
retaining the SAME full original line configuration. The genuine reverse
pair kernel exchanges both its input pair and its output pair. Its exact
branch covariance keeps the signed time unchanged. Commuting the two
distinct-coordinate writes then gives the SAME full original output state.

Thus the two EXISTING reverseCollisionLiveLineKernel values are equal as
kernels, for arbitrary real radius and natural dimension. Original line
labels and every spectator phase are not relabeled, integrated away or
assumed independent. No contact, nonzero mass, Markovness or desired kernel
identity is supplied. The joint-test consequence permits any initial
measure, including a singular one, because the equality is pointwise.

This is not a change to an atom presentation family and does not assert a
mixed fixed-end operator or unrestricted Delta identity.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ReverseLiveOwnerSwap

open Classical MeasureTheory ProbabilityTheory
open CollisionJointReversal LiveLineJointReversal
open scoped ENNReal ProbabilityTheory

noncomputable section

variable {M : RawIncidence} {d : ℕ}
variable (first second : M.Line) (distinct : first ≠ second)

include distinct

local notation "Pair" => PhasePoint d × PhasePoint d
local notation "Lines" => Definition73LinePhaseConfiguration d M

private theorem swapped_output_write (top : Lines) (output : ℝ × Pair) :
    (output.1,
      Function.update (Function.update top second output.2.2) first output.2.1) =
        (output.1,
          Function.update (Function.update top first output.2.1) second output.2.2) := by
  exact congrArg (fun state : Lines => (output.1, state))
    (Function.update_comm distinct.symm output.2.2 output.2.1 top)

/-- Exact equality of the EXISTING kernels after exchanging only the
enumeration of the two original owners. The input and output carriers
are the SAME original full line states and the SAME signed time. -/
theorem reverseCollisionLiveLineKernel_ownerSwap (epsilon : ℝ) :
    reverseCollisionLiveLineKernel (d := d) first second distinct epsilon =
      reverseCollisionLiveLineKernel second first distinct.symm epsilon := by
  apply Kernel.ext
  intro top
  symm
  have hswappedReader : Measurable (fun output : ℝ × Pair =>
      (output.1,
        Function.update (Function.update top second output.2.1) first output.2.2)) := by
    fun_prop
  have hpair := FixedTopSlotSurface.reverseContactKernel_branchSwap
    epsilon (top first, top second)
  change reverseContactKernel d epsilon (top second, top first) = _ at hpair
  rw [reverseCollisionLiveLineKernel_apply, reverseCollisionLiveLineKernel_apply,
    hpair, Measure.map_map hswappedReader
      (definition73LocalTimePhaseBranchSwap d).measurable]
  apply Measure.map_congr
  apply Filter.Eventually.of_forall
  intro output
  change (output.1,
    Function.update (Function.update top second output.2.2) first output.2.1) =
      (output.1,
        Function.update (Function.update top first output.2.1) second output.2.2)
  exact swapped_output_write first second distinct top output

/-- The SAME joint observable of recovered full bottom, original full top
and signed time has the same integral under ANY supplied top measure.
No native-volume or independence substitution is involved. Even the test
needs no extra measurability premise for this consequence of kernel equality. -/
theorem lintegral_reverseCollisionLiveLineKernel_ownerSwap
    (epsilon : ℝ) (mu : Measure Lines) (Q : ℝ × (Lines × Lines) → ℝ≥0∞) :
    (∫⁻ top, ∫⁻ output, Q (output.1, (output.2, top))
      ∂reverseCollisionLiveLineKernel first second distinct epsilon top ∂mu) =
      ∫⁻ top, ∫⁻ output, Q (output.1, (output.2, top))
        ∂reverseCollisionLiveLineKernel second first distinct.symm epsilon top ∂mu := by
  rw [reverseCollisionLiveLineKernel_ownerSwap first second distinct epsilon]

end

end Boltzmann.Molecule.ReverseLiveOwnerSwap
