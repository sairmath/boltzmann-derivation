module

public import Boltzmann.Molecule.Section14RootSegmentNoTwo
public import Boltzmann.Molecule.Section14RegularizedNoFour

/-!
# The actual physical DOWN pair has a newly created fixed end

The original realized input supplies NoTwo, before the root segment was
split. A 33A occurrence in the same complete DOWN execution consequently
has a fixed port created after initial regularization. This is the
specific boundary-source fact used by Point 5's two-case good-piece split.
No creator chronology or good-piece cardinality is assumed or asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.LabeledMolecule
open Classical RetainedFixedTopDisintegration
open scoped NNReal
noncomputable section

variable (M : LabeledMolecule)
  (uniqueRoot : MoleculeData.HasUniqueRootLabeledOne M)
  (connected : ∀ line : M.data.incidence.Line,
    HardSphere.definition57ExactComponentOfLine M (M.section14RootLine uniqueRoot) =
      HardSphere.definition57ExactComponentOfLine M line)
  (hasAtom : Nonempty M.data.incidence.Atom)

local notation "Boundary" => M.section14RootBoundary uniqueRoot connected hasAtom
local notation "Root" => M.section14RootSegmentFixedTop uniqueRoot connected hasAtom

/-- A literal 33A piece of the actual regularized input has at least one
fixed port created by the free cuts following Point 4. The source property
comes from the original associated physical reduction's own coordinates. -/
theorem section14RegularizedData_physical_pair_has_new_fixed_port
    (noLinks : M.data.incidence.linkCount = 0)
    {d N : ℕ} {epsilon : ℝ} {gamma : HardSphere.RawTrajectory d N} {tau : ℝ≥0}
    (reduction : AssociatedTopologicalReduction M.data epsilon gamma tau)
    (presentations : M.data.incidence.Definition73AtomBranchPresentationFamily)
    (regular : ∀ atom : M.data.incidence.Atom,
      (reduction.absoluteClockEdgePhase, reduction.absoluteClockAtomTimes) ∈
        (presentations atom).definition73RegularContactStateSet epsilon)
    {S A : Finset (M.section14RegularizedData uniqueRoot connected hasAtom noLinks).incidence.Atom}
    (pair : (M.section14RegularizedData uniqueRoot connected hasAtom noLinks).incidence.PieceIsThirtyThreeA S A) :
    ∃ atom ∈ A, ((M.section14RegularizedData uniqueRoot connected hasAtom noLinks).incidence.newlyFixedPortsAt
      Finset.univ S atom).Nonempty := by
  have noTwo := reduction.noTwoOvSegments_of_regularContact presentations regular
  have markedNoTwo : (Boundary).data.incidence.NoTwoOvSegments := by
    intro a b distinct first second firstA firstB secondA secondB
    change M.data.incidence.SameMaximalOvSegment first second
    have originalMember (edge : M.data.incidence.Edge) (atom : M.data.incidence.Atom)
        (member : atom ∈ (Boundary).data.incidence.segmentAtoms edge) :
        atom ∈ M.data.incidence.segmentAtoms edge := by
      obtain ⟨port, atAtom, same⟩ := ((Boundary).data.incidence.mem_segmentAtoms edge atom).mp member
      exact (M.data.incidence.mem_segmentAtoms edge atom).mpr ⟨port, atAtom, same⟩
    exact noTwo a b distinct first second (originalMember first a firstA)
      (originalMember first b firstB) (originalMember second a secondA) (originalMember second b secondB)
  exact Section14RootSegment.incidence_thirtyThreeA_has_new_fixed_port Root
    (Boundary).wellFormed.linePathWellFormed (Boundary).wellFormed.parentAcyclic
    (M.section14RootSegment_uniqueFixed uniqueRoot connected hasAtom) markedNoTwo
    (Boundary).wellFormed.atomsHaveTwoTopPorts (Boundary).wellFormed.atomsHaveTwoBottomPorts pair

end
end Boltzmann.Molecule.LabeledMolecule
