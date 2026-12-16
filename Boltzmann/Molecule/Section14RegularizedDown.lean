module

public import Boltzmann.Molecule.Section14RootSegmentNoTwo
public import Boltzmann.Molecule.Cutting.Prop122DownOne
public import Boltzmann.Molecule.Section10.PhysicalNoTwoRegular

/-!
# Actual Section 14 regularization enters the published DOWN theorem

The original physical reduction and its own regular contact coordinates
supply Proposition 10.4(2). Root marking changes no segment incidence,
and the literal root-segment split preserves the property. Together with
the produced Point 4 regularity and no-bottom-fixed-end boundary, these
facts give a complete DOWN run and the published elementary-piece shapes.
This is the Point 5 input for the subsequent good-piece count; no target
NoTwo, degree or piece-shape conclusion is assumed.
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

/-- Original segment incidence passes through both the actual one-root
marking and the actual Point 4 split. -/
theorem section14RegularizedData_noTwoOvSegments
    (noLinks : M.data.incidence.linkCount = 0) (noTwo : M.data.incidence.NoTwoOvSegments) :
    (M.section14RegularizedData uniqueRoot connected hasAtom noLinks).incidence.NoTwoOvSegments := by
  apply Section14RootSegment.incidence_noTwoOvSegments Root
    (Boundary).wellFormed.linePathWellFormed (Boundary).wellFormed.parentAcyclic
  intro a b distinct first second firstA firstB secondA secondB
  change M.data.incidence.SameMaximalOvSegment first second
  have originalMember (edge : M.data.incidence.Edge) (atom : M.data.incidence.Atom)
      (member : atom ∈ (Boundary).data.incidence.segmentAtoms edge) :
      atom ∈ M.data.incidence.segmentAtoms edge := by
    obtain ⟨port, atAtom, same⟩ := ((Boundary).data.incidence.mem_segmentAtoms edge atom).mp member
    exact (M.data.incidence.mem_segmentAtoms edge atom).mpr ⟨port, atAtom, same⟩
  exact noTwo a b distinct first second (originalMember first a firstA)
    (originalMember first b firstB) (originalMember second a secondA) (originalMember second b secondB)

/-- The original genuinely realized regular input supplies a complete
DOWN run on its concrete regularization. Every nonempty output piece is
elementary and neither a 44 nor a 33B piece. This does not yet assert the
number of good pieces or the cluster-by-cluster Choice 2 execution. -/
theorem section14RegularizedData_physical_down_run
    (noLinks : M.data.incidence.linkCount = 0)
    {d N : ℕ} {epsilon : ℝ} {gamma : HardSphere.RawTrajectory d N} {tau : ℝ≥0}
    (reduction : AssociatedTopologicalReduction M.data epsilon gamma tau)
    (presentations : M.data.incidence.Definition73AtomBranchPresentationFamily)
    (regular : ∀ atom : M.data.incidence.Atom,
      (reduction.absoluteClockEdgePhase, reduction.absoluteClockAtomTimes) ∈
        (presentations atom).definition73RegularContactStateSet epsilon) :
    let output := (M.section14RegularizedData uniqueRoot connected hasAtom noLinks).incidence
    ∃ fin : RawIncidence.DownState output,
      output.DownReaches output.initialDownState fin ∧ fin.remaining = ∅ ∧
      ∀ (st : RawIncidence.DownState output) (A : Finset output.Atom)
        (next : RawIncidence.DownState output),
        output.d122a_DownStepOccursIn output.initialDownState fin st A next →
        A.Nonempty →
        (output.PieceIsTwo st.remaining A ∨ output.PieceIsThree st.remaining A ∨
          output.PieceIsFour st.remaining A ∨ output.PieceIsThirtyThreeA st.remaining A) ∧
        output.PieceIsElementary st.remaining A ∧
        ¬ output.PieceIsFortyFour st.remaining A ∧ ¬ output.PieceIsThirtyThreeB st.remaining A := by
  apply RawIncidence.d122a_proposition122Down_one
  · exact Section14RootSegment.incidence_linePathWellFormed Root
      (Boundary).wellFormed.linePathWellFormed (Boundary).wellFormed.parentAcyclic
  · exact Section14RootSegment.incidence_parentAcyclic Root (Boundary).wellFormed.parentAcyclic
  · exact M.section14RegularizedData_isRegular uniqueRoot connected hasAtom noLinks
  · exact (Boundary).wellFormed.atomsHaveTwoTopPorts
  · exact (Boundary).wellFormed.atomsHaveTwoBottomPorts
  · exact M.section14RegularizedData_noTwoOvSegments uniqueRoot connected hasAtom noLinks
      (reduction.noTwoOvSegments_of_regularContact presentations regular)
  · exact (M.section14RegularizedData_down_boundary uniqueRoot connected hasAtom noLinks).1

end
end Boltzmann.Molecule.LabeledMolecule
