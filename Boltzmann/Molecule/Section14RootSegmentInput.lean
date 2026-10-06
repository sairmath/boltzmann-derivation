module

public import Boltzmann.Molecule.Section14RootSegmentData
public import Boltzmann.Molecule.Section14RootBoundaryConvention

/-!
# Apply Point 4 to the original Section 14 root-boundary molecule

The previously constructed paper boundary supplies exactly its original
fixed root end and the unique-fixed-end fact required for regularization.
The actual no-link, single-layer input therefore produces a well-formed
regular molecule. No independently chosen output or target certificate is
introduced. Its native operator comparison remains a separate obligation.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.LabeledMolecule
open Classical RetainedFixedTopDisintegration
noncomputable section

variable (M : LabeledMolecule)
  (uniqueRoot : MoleculeData.HasUniqueRootLabeledOne M)
  (connected : ∀ line : M.data.incidence.Line,
    HardSphere.definition57ExactComponentOfLine M (M.section14RootLine uniqueRoot) =
      HardSphere.definition57ExactComponentOfLine M line)
  (hasAtom : Nonempty M.data.incidence.Atom)

local notation "Boundary" => M.section14RootBoundary uniqueRoot connected hasAtom

/-- The literal original top end in the already proved paper root marking. -/
def section14RootSegmentFixedTop : FixedTopEdge (Boundary).data.incidence := by
  let top := (Boundary).wellFormed.lineEndWellFormed.topEndOf (M.section14RootLine uniqueRoot)
  refine ⟨top, ((Boundary).data.incidence.mem_fixedEndEdges top.val).mpr ?_⟩
  exact (M.section14RootBoundary_fixed_iff uniqueRoot connected hasAtom top.val).mpr
    (M.section14RootBoundary_root_top uniqueRoot connected hasAtom)

/-- The actual paper root-boundary operation supplies the unique fixed end. -/
theorem section14RootSegment_uniqueFixed (edge : (Boundary).data.incidence.Edge)
    (fixed : (Boundary).data.incidence.edgeForm edge = .nonemptyEnd .fixed) :
    edge = (M.section14RootSegmentFixedTop uniqueRoot connected hasAtom).1.1 := by
  exact ((M.section14RootBoundary_fixed_iff uniqueRoot connected hasAtom edge).mp fixed).trans
    (M.section14RootBoundary_root_top uniqueRoot connected hasAtom).symm

/-- The concrete root-segment regularization of the original paper input. -/
def section14RegularizedData (noLinks : M.data.incidence.linkCount = 0) : MoleculeData :=
  Section14RootSegment.data (Boundary).data (Boundary).wellFormed
    (M.section14RootSegmentFixedTop uniqueRoot connected hasAtom) noLinks

theorem section14RegularizedData_wellFormed (noLinks : M.data.incidence.linkCount = 0)
    (singleLayer : M.data.layers.bounds.ellLo = M.data.layers.bounds.ellHi) :
    (M.section14RegularizedData uniqueRoot connected hasAtom noLinks).WellFormed :=
  Section14RootSegment.data_wellFormed (Boundary).data (Boundary).wellFormed
    (M.section14RootSegmentFixedTop uniqueRoot connected hasAtom) noLinks singleLayer

/-- Point 4 regularity now holds on the output of the actual paper input. -/
theorem section14RegularizedData_isRegular (noLinks : M.data.incidence.linkCount = 0) :
    (M.section14RegularizedData uniqueRoot connected hasAtom noLinks).incidence.IsRegular :=
  Section14RootSegment.data_isRegular (Boundary).data (Boundary).wellFormed
    (M.section14RootSegmentFixedTop uniqueRoot connected hasAtom) noLinks
    (M.section14RootSegment_uniqueFixed uniqueRoot connected hasAtom)

end
end Boltzmann.Molecule.LabeledMolecule
