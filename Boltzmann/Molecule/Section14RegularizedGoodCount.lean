module

public import Boltzmann.Molecule.Section14RootFirstPair
public import Boltzmann.Molecule.Section14RootFirstGoodCount
public import Boltzmann.Molecule.Section14RootBoundaryFiniteCoordinates

/-!
# Actual positive-rho regularized input has a good piece in both subcases

Section 14.3 Point 5: the original physical input supplies the complete
root-first execution and its first 33A. Both reference ends and their
copied regular-contact phases are produced on that very execution.
Definition 9.4 gives a positive good count in each of the two subcases.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.LabeledMolecule
open Classical RetainedFixedTopDisintegration
open scoped NNReal
noncomputable section

private theorem recorded_append {M : RawIncidence} {start middle finish : RawIncidence.DownState M}
    {first second : List (Finset M.Atom × Finset M.Atom)}
    (before : M.proposition133DownRecordedRun start first middle)
    (after : M.proposition133DownRecordedRun middle second finish) :
    M.proposition133DownRecordedRun start (first ++ second) finish := by
  induction before with
  | nil _ => exact after
  | bookkeeping step empty _ ih => exact .bookkeeping step empty (ih after)
  | cut step nonempty _ ih => exact .cut step nonempty (ih after)

private theorem regularized_recorded_excluded
    (M : LabeledMolecule) (uniqueRoot : MoleculeData.HasUniqueRootLabeledOne M)
    (connected : ∀ line : M.data.incidence.Line,
      HardSphere.definition57ExactComponentOfLine M (M.section14RootLine uniqueRoot) =
        HardSphere.definition57ExactComponentOfLine M line)
    (hasAtom : Nonempty M.data.incidence.Atom) (noLinks : M.data.incidence.linkCount = 0)
    (noTwo : M.data.incidence.NoTwoOvSegments)
    (R : (M.section14RegularizedData uniqueRoot connected hasAtom noLinks).incidence.proposition1217Run)
    {fin : RawIncidence.DownState (M.section14RegularizedData uniqueRoot connected hasAtom noLinks).incidence}
    (recorded : (M.section14RegularizedData uniqueRoot connected hasAtom noLinks).incidence.proposition133DownRecordedRun
      (M.section14RegularizedData uniqueRoot connected hasAtom noLinks).incidence.initialDownState R.steps fin) :
    let output := (M.section14RegularizedData uniqueRoot connected hasAtom noLinks).incidence
    ∀ entry ∈ R.steps, ¬ output.PieceIsThirtyThreeB entry.1 entry.2 ∧
      ¬ output.PieceIsFour entry.1 entry.2 ∧ ¬ output.PieceIsFortyFour entry.1 entry.2 := by
  intro output entry member
  let boundary := M.section14RootBoundary uniqueRoot connected hasAtom
  let root := M.section14RootSegmentFixedTop uniqueRoot connected hasAtom
  obtain ⟨current, next, state, occurs⟩ := RawIncidence.section14_recorded_down_occurs recorded entry member
  have excluded := M.section14RegularizedData_down_not_four uniqueRoot connected hasAtom noLinks occurs
  have shapes := output.d122a_downRun_pieceShape
    (Section14RootSegment.incidence_linePathWellFormed root
      boundary.wellFormed.linePathWellFormed boundary.wellFormed.parentAcyclic)
    (Section14RootSegment.incidence_parentAcyclic root boundary.wellFormed.parentAcyclic)
    (M.section14RegularizedData_isRegular uniqueRoot connected hasAtom noLinks)
    boundary.wellFormed.atomsHaveTwoTopPorts boundary.wellFormed.atomsHaveTwoBottomPorts
    (M.section14RegularizedData_noTwoOvSegments uniqueRoot connected hasAtom noLinks noTwo)
    (M.section14RegularizedData_down_boundary uniqueRoot connected hasAtom noLinks).1 occurs
    (output.proposition1217_pieceIsElementary_nonempty (R.elementary entry member))
  rw [state] at excluded shapes
  exact ⟨shapes.2.2.2, excluded, shapes.2.2.1⟩

/-- On the actual copied regular-contact support, an original physical
positive-rho input supplies a complete elementary execution with at least
one good piece in both near/far subcases. No cycle-survival, creator,
phase-identification or good-count premise is added to the input. -/
theorem section14RegularizedData_physical_good_count
    (M : LabeledMolecule) (uniqueRoot : MoleculeData.HasUniqueRootLabeledOne M)
    (connected : ∀ line : M.data.incidence.Line,
      HardSphere.definition57ExactComponentOfLine M (M.section14RootLine uniqueRoot) =
        HardSphere.definition57ExactComponentOfLine M line)
    (hasAtom : Nonempty M.data.incidence.Atom) (noLinks : M.data.incidence.linkCount = 0)
    {d N : ℕ} {epsilon : ℝ} {gamma : HardSphere.RawTrajectory d N} {tau : ℝ≥0}
    (reduction : AssociatedTopologicalReduction M.data epsilon gamma tau)
    (presentations : M.data.incidence.Definition73AtomBranchPresentationFamily)
    (contacts : ∀ atom : M.data.incidence.Atom,
      (reduction.absoluteClockEdgePhase, reduction.absoluteClockAtomTimes) ∈
        (presentations atom).definition73RegularContactStateSet epsilon)
    (positive : 0 < M.data.incidence.recollisionNumber M.wellFormed.bondOrientation Finset.univ) :
    let output := (M.section14RegularizedData uniqueRoot connected hasAtom noLinks).incidence
    let boundary := M.section14RootBoundary uniqueRoot connected hasAtom
    let root := M.section14RootSegmentFixedTop uniqueRoot connected hasAtom
    let original := fun atom => M.section14RootBoundaryPresentationEquiv uniqueRoot connected hasAtom atom
      (presentations atom)
    let support : Set (RawIncidence.Definition94Variables d output) :=
      Section14RootSegment.stateCopy root ''
        {state : Definition73AllEdgeRealAssociatedVariables d boundary.data.incidence |
          ∀ atom, state ∈ (original atom).definition73RegularContactStateSet epsilon}
    ∃ (R : output.proposition1217Run) (first second : output.Edge),
      R.start = Finset.univ ∧ R.remaining = ∅ ∧
      (∀ entry ∈ R.steps, ¬ output.PieceIsThirtyThreeB entry.1 entry.2 ∧
        ¬ output.PieceIsFour entry.1 entry.2 ∧ ¬ output.PieceIsFortyFour entry.1 entry.2) ∧
      ∀ (links : InitialLinkData output) (layers : LayerData output) (index : Fin 2),
        let ctx : RawIncidence.GoodnessContext d output := ⟨epsilon,
          support ∩ RawIncidence.nearFarCases d output epsilon first second index, links, layers⟩
        1 ≤ ctx.goodCount (output.section14RecordedPieces R.steps) := by
  intro output boundary root original support
  obtain ⟨fin, current, next, R, before, after, A, start, finish, steps,
    priorRun, pairStep, suffix, pair, threes, rootRemoved⟩ :=
    M.section14RegularizedData_physical_root_first_pair uniqueRoot connected hasAtom noLinks
      reduction presentations contacts positive
  have noTwo := reduction.noTwoOvSegments_of_regularContact presentations contacts
  have boundaryNoTwo : boundary.data.incidence.NoTwoOvSegments := by
    intro a b distinct first second firstA firstB secondA secondB
    change M.data.incidence.SameMaximalOvSegment first second
    have oldMember (edge : M.data.incidence.Edge) (atom : M.data.incidence.Atom)
        (member : atom ∈ boundary.data.incidence.segmentAtoms edge) :
        atom ∈ M.data.incidence.segmentAtoms edge := by
      obtain ⟨port, atAtom, same⟩ := (boundary.data.incidence.mem_segmentAtoms edge atom).mp member
      exact (M.data.incidence.mem_segmentAtoms edge atom).mpr ⟨port, atAtom, same⟩
    exact noTwo a b distinct first second (oldMember first a firstA) (oldMember first b firstB)
      (oldMember second a secondA) (oldMember second b secondB)
  obtain ⟨rootPort, rootOwner, rootSide, rootEdge⟩ :=
    (M.data.incidence.edgeAtAtomOnSide_iff _ _ _).mp
      (M.section14RootAtom_spec uniqueRoot connected hasAtom).1
  have rootOwnerBoundary : boundary.data.incidence.portAtom rootPort =
      M.section14RootAtom uniqueRoot connected hasAtom := rootOwner
  have atRoot : boundary.data.incidence.portEdge rootPort = root.1.1 :=
    rootEdge.trans (M.section14RootBoundary_root_top uniqueRoot connected hasAtom).symm
  have rootRun : output.proposition133DownRecordedRun output.initialDownState
      ((Finset.univ, {boundary.data.incidence.portAtom rootPort}) :: before) current := by
    rw [rootOwnerBoundary]; exact priorRun
  have rootThrees : ∀ entry ∈ (Finset.univ, {boundary.data.incidence.portAtom rootPort}) :: before,
      output.PieceIsThree entry.1 entry.2 := by rw [rootOwnerBoundary]; exact threes
  have rootAbsent : boundary.data.incidence.portAtom rootPort ∉ current.remaining := by
    rw [rootOwnerBoundary]; exact rootRemoved
  have record : R.steps = ((Finset.univ, {boundary.data.incidence.portAtom rootPort}) :: before) ++
      (current.remaining, A) :: after := by rw [rootOwnerBoundary]; exact steps
  obtain ⟨first, second, good⟩ := Section14RootSegment.incidence_root_first_good_count root
    boundary.wellFormed.linePathWellFormed boundary.wellFormed.parentAcyclic
    (M.section14RootSegment_uniqueFixed uniqueRoot connected hasAtom) boundaryNoTwo
    boundary.wellFormed.atomsHaveTwoTopPorts boundary.wellFormed.atomsHaveTwoBottomPorts
    rootPort atRoot rootSide R record rootRun rootThrees rootAbsent pair epsilon original (d := d)
  refine ⟨R, first, second, start, finish, ?_, good⟩
  have pairNonempty : A.Nonempty := Finset.card_pos.mp (by
    have two := output.card_eq_two_of_pieceIsThirtyThree pair.1
    omega)
  have recorded : output.proposition133DownRecordedRun output.initialDownState R.steps fin := by
    rw [steps]
    exact recorded_append priorRun (.cut pairStep pairNonempty suffix)
  exact regularized_recorded_excluded M uniqueRoot connected hasAtom noLinks noTwo R recorded

end
end Boltzmann.Molecule.LabeledMolecule
