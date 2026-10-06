module

public import Boltzmann.HardSphere.RegularStrictCollisionEventEnumeration
public import Boltzmann.HardSphere.ActualCollisionFullOutgoingState
public import Boltzmann.Molecule.ActualCollisionBranchPartialEquiv

/-!
# The same canonical actual event on the original line carrier

Locked source: arXiv:2408.07818v3, Definitions 3.7 and 3.15--3.17,
Definition 4.3 and Appendix A, printed pages 27, 29--30, 35 and 186--188.
The sorted strict-past event has an existing specified physical ordered
pair. Here that SAME pair is pulled back through the supplied physical
line labeling. Neither another pair witness nor another event is chosen.

An actual modified-dynamics certificate and a full incoming affine reader
then derive membership in the genuine contact branch, its EXACT selector
time, and the complete physical outgoing right limit for this fixed pair.
The right limit is not substituted for the incoming trajectory value.

No E-specific rule, associated reduction, oracle, extra pair alignment,
terminal exclusion, initial genericity or measurable event selection is
assumed. This is a single-event helper, not a whole-word realization.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

open scoped NNReal Topology

noncomputable section

namespace Boltzmann.HardSphere.RegularTrajectoryOn

open Boltzmann.Molecule

variable {M : RawIncidence} {d : ℕ} {epsilon : ℝ}
    {gamma : RawTrajectory d M.lineCount} {query : ℝ≥0}
    (regular : RegularTrajectoryOn epsilon gamma query)
    (labels : NormalizedLineLabeling M)

/-- Pull back the already specified physical event pair to the original
line carrier. Distinctness follows from the SAME physical pair. -/
def strictPastCollisionLinePair (index : Fin regular.strictPastCollisionCount) :
    {pair : M.Line × M.Line // pair.1 ≠ pair.2} :=
  ⟨(labels.symm (regular.strictPastCollisionOrderedPair index).1.1,
    labels.symm (regular.strictPastCollisionOrderedPair index).1.2),
    fun equal => (regular.strictPastCollisionOrderedPair index).2
      (labels.symm.injective equal)⟩

/-- The first line retains the first physical label of the actual event. -/
theorem strictPastCollisionLinePair_first_label
    (index : Fin regular.strictPastCollisionCount) :
    labels (regular.strictPastCollisionLinePair labels index).1.1 =
      (regular.strictPastCollisionOrderedPair index).1.1 :=
  labels.apply_symm_apply _

/-- The second line retains the second physical label of the actual event. -/
theorem strictPastCollisionLinePair_second_label
    (index : Fin regular.strictPastCollisionCount) :
    labels (regular.strictPastCollisionLinePair labels index).1.2 =
      (regular.strictPastCollisionOrderedPair index).1.2 :=
  labels.apply_symm_apply _

/-- The unordered labeled line pair is the SAME original event endpoint
pair, by the existing actual collision-pair reader. -/
theorem strictPastCollisionLinePair_particlePair
    (index : Fin regular.strictPastCollisionCount) :
    Sym2.map labels
        (Sym2.mk (regular.strictPastCollisionLinePair labels index).1.1
          (regular.strictPastCollisionLinePair labels index).1.2) =
      (regular.strictPastCollisionOccurrenceEquiv index).1.particlePair := by
  rw [Sym2.map_mk, regular.strictPastCollisionLinePair_first_label labels index,
    regular.strictPastCollisionLinePair_second_label labels index]
  exact (regular.strictPastCollisionOrderedPair_particlePair index).symm

/-- This exact line pair, not an existential replacement pair, is an
actual ordered collision at the original sorted event time. -/
theorem strictPastCollisionLinePair_collision
    (index : Fin regular.strictPastCollisionCount) :
    ∃ normal : Velocity d,
      CollisionAtPair epsilon gamma (regular.strictPastCollisionTime index)
        (labels (regular.strictPastCollisionLinePair labels index).1.1)
        (labels (regular.strictPastCollisionLinePair labels index).1.2) normal := by
  rw [regular.strictPastCollisionLinePair_first_label labels index,
    regular.strictPastCollisionLinePair_second_label labels index]
  exact regular.strictPastCollisionOrderedPair_collision index

end Boltzmann.HardSphere.RegularTrajectoryOn

namespace Boltzmann.HardSphere.ModifiedDynamicsCertificate

open Filter Set Boltzmann.Molecule

/-- For the SAME canonical strict-past event pair, derive the actual branch
source, literal selected event time and full physical outgoing right limit.
The supplied affine reader is used as given; no phase alignment is inferred
from matching counts or from equality of a final word output. -/
theorem actualCanonicalEvent_fullUpdate
    {M : RawIncidence} {d : ℕ} {epsilon : ℝ}
    {Pro : ModifiedGoverningProperty d M.lineCount epsilon}
    {initial : Configuration d M.lineCount} {query : ℝ≥0}
    (certificate : ModifiedDynamicsCertificate epsilon Pro initial)
    (labels : NormalizedLineLabeling M)
    (regular : RegularTrajectoryOn epsilon certificate.trajectory query)
    (index : Fin regular.strictPastCollisionCount)
    (phases : Definition73LinePhaseConfiguration d M)
    (reader : ∀ line,
      certificate.trajectory (regular.strictPastCollisionTime index) (labels line) =
        Kinetic.freeTransport (regular.strictPastCollisionTime index : ℝ) (phases line)) :
    let pair := regular.strictPastCollisionLinePair labels index
    phases ∈ (definition73ActualCollisionBranch certificate.diameter_positive
      pair.1.1 pair.1.2 pair.2).source ∧
      definition73ActualCollisionContactTime epsilon (phases pair.1.1, phases pair.1.2) =
        (regular.strictPastCollisionTime index : ℝ) ∧
      Tendsto certificate.trajectory
        (𝓝[Ioi (regular.strictPastCollisionTime index)] (regular.strictPastCollisionTime index))
        (𝓝 (fun particle => Kinetic.freeTransport (regular.strictPastCollisionTime index : ℝ)
          (definition73ActualCollisionBranch certificate.diameter_positive
            pair.1.1 pair.1.2 pair.2 phases (labels.symm particle)))) := by
  obtain ⟨normal, collision⟩ := regular.strictPastCollisionLinePair_collision labels index
  obtain ⟨source, selected, outgoing⟩ :=
    actualCollision_selectedTime_and_twoLineUpdate_rightGerm
      certificate.diameter_positive certificate.admissible labels phases collision reader
  refine ⟨source, selected, ?_⟩
  apply tendsto_pi_nhds.mpr
  intro particle
  have coordinate := (tendsto_pi_nhds.mp outgoing) (labels.symm particle)
  simpa only [labels.apply_symm_apply, definition73ActualCollisionBranch_apply] using coordinate

end Boltzmann.HardSphere.ModifiedDynamicsCertificate

end
