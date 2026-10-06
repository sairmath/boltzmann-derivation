module

public import Boltzmann.Molecule.Section14RootSegmentOriginalInput
public import Boltzmann.Molecule.Section14RootSegmentInput

/-!
# Point 4 on the actual single-layer Section 14 paper molecule

The existing paper boundary supplies the unique original fixed root. The
actual no-link single-layer construction supplies the well-formed regular
output. The proved native comparison now equates its integral of the SAME
original full input with the original integral, at every fixed root.
This is the operator input to the remaining Section 14 subleading cuts;
no physical-IN identification or final estimate is claimed here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.LabeledMolecule
open Classical MeasureTheory RetainedFixedTopDisintegration
noncomputable section

variable (M : LabeledMolecule)
  (uniqueRoot : MoleculeData.HasUniqueRootLabeledOne M)
  (connected : ∀ line : M.data.incidence.Line,
    HardSphere.definition57ExactComponentOfLine M (M.section14RootLine uniqueRoot) =
      HardSphere.definition57ExactComponentOfLine M line)
  (hasAtom : Nonempty M.data.incidence.Atom)

local notation "Boundary" => M.section14RootBoundary uniqueRoot connected hasAtom
local notation "Root" => M.section14RootSegmentFixedTop uniqueRoot connected hasAtom

/-- The actual paper input and actual well-formed regularized output have
the same signed, normalized full-input integral, including the original D. -/
theorem section14Regularized_original_input {d : ℕ}
    (noLinks : M.data.incidence.linkCount = 0)
    (singleLayer : M.data.layers.bounds.ellLo = M.data.layers.bounds.ellHi)
    (originalSchedule : (Boundary).data.incidence.Definition73AtomLinearization)
    (original : (Boundary).data.incidence.Definition73AtomBranchPresentationFamily)
    {epsilon : ℝ} (positive : 0 < epsilon) (fixed : FixedTopPhase d (Boundary).data.incidence)
    (tau : PositiveLayerWidth) (g : PhasePoint d → ℝ) (measurableG : Measurable g) :
    (-1 : ℝ) ^ (Boundary).data.incidence.overlapAtoms.card *
      definition73AssociatedEpsilonFactor d (Boundary).data.incidence epsilon *
      (∫ state, (Boundary).data.section14InputQ tau g state
        ∂retainedFixedTopKernel originalSchedule (Boundary).wellFormed.linePathWellFormed
          original epsilon fixed) =
    (-1 : ℝ) ^ (M.section14RegularizedData uniqueRoot connected hasAtom noLinks).incidence.overlapAtoms.card *
      definition73AssociatedEpsilonFactor d
        (M.section14RegularizedData uniqueRoot connected hasAtom noLinks).incidence epsilon *
      (∫ state, (Boundary).data.section14InputQ tau g (Section14RootSegment.stateRecover Root state)
        ∂retainedFixedTopKernel (Section14RootSegment.schedule Root originalSchedule)
          (M.section14RegularizedData_wellFormed uniqueRoot connected hasAtom noLinks singleLayer).linePathWellFormed
          (Section14RootSegment.presentations Root original) epsilon (fun _ => fixed Root)) := by
  exact Section14RootSegment.signed_normalized_original_input (Boundary).data Root
    originalSchedule (Boundary).wellFormed.linePathWellFormed (Boundary).wellFormed.parentAcyclic
    (M.section14RootSegment_uniqueFixed uniqueRoot connected hasAtom) original positive fixed tau g measurableG

end
end Boltzmann.Molecule.LabeledMolecule
