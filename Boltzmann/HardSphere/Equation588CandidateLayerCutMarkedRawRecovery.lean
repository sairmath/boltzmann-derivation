module

public import Boltzmann.HardSphere.Equation588CandidateLayerCutEdgeFormRecovery
public import Boltzmann.HardSphere.Equation588CandidateLayerCutIsomorphism

/-!
# Exact raw-incidence restoration from retained fixed-boundary marks

Source: Definitions 3.1--3.3, pages 25--27; the merge surrounding
(5.87)--(5.94) and Figure 11, pages 57--59; and the ordinary submolecule
rule in Definition 8.1(3), pages 67--68 of the locked paper.

The actual ordinary cut loses the status of consumed fixed ends. We retain
exactly that finite decoration and decode it by changing only the marked
edge forms. All five identity carriers and every other raw field are those
of the actual cut, including its actual initial-link identity count. The
decoded raw incidence is unconditionally isomorphic to the selected source
piece through the existing complete carrier maps.

The original cut is NOT modified, and the marks are extra source data, not
information recoverable from the glued target alone. The uniqueness theorem
restricts competing marks to free nonempty cut ends: arbitrary marks need
not be unique because marking an already-fixed edge changes nothing.
This raw-level bridge does not include layers, initial-link endpoints,
labels, trajectories, physical support, a quotient inverse or weighted (5.88).
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.Molecule.RawIncidence

/-- Decode retained fixed-end marks on unchanged raw identity carriers.
No well-formedness or admissibility of arbitrary marks is asserted. -/
def withFixedEndMarks (raw : RawIncidence) (marks : Finset raw.Edge) : RawIncidence :=
  { raw with edgeForm := fun edge =>
      if edge ∈ marks then .nonemptyEnd .fixed else raw.edgeForm edge }

end Boltzmann.Molecule.RawIncidence

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Classical

variable {parameters : Proposition325Parameters}
variable {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
variable (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
variable (piece : PositiveCumulantLayerIndex ell.1)

local notation "Cut" => MoleculeData.incidence (MoleculeData.layerCutMoleculeData
  (equation588CandidateMoleculeData sequence)
  (equation588CandidateMoleculeData_wellFormed sequence)
  (equation588CandidatePieceLayer piece))
local notation "Piece" => MoleculeData.incidence (LabeledMolecule.data
  (Subtype.val (Equation587ExactRegularRepresentativeSequence.pieces sequence piece)))

/-- A separately named decoded raw object: the actual ordinary cut plus
precisely the consumed-fixed source-end marks. It is not the ordinary cut. -/
def equation588CandidateLayerCutRestoredRawIncidence : RawIncidence :=
  (Cut).withFixedEndMarks (equation588CandidateLayerCutConsumedFixedMarks sequence piece)

/-- All raw data of the selected source piece are recovered from the actual
cut and the retained marks, with no consumed-free or label-kernel premise.
Initial links are preserved as identities only at this raw level. -/
def equation588CandidateLayerCutRestoredRawIncidenceIso :
    RawIncidenceIso (equation588CandidateLayerCutRestoredRawIncidence sequence piece)
      (Piece) where
  atomEquiv := equation588CandidateLayerCutAtomEquiv sequence piece
  edgeEquiv := equation588CandidateLayerCutEdgeEquiv sequence piece
  portEquiv := equation588CandidateLayerCutPortEquiv sequence piece
  lineEquiv := equation588CandidateLayerCutLineEquiv sequence piece
  linkEquiv := equation588CandidateLayerCutLinkEquiv sequence piece
  atomKind_map := equation588CandidateLayerCutAtomEquiv_kind sequence piece
  edgeForm_map := equation588CandidateLayerCut_sourceEdgeForm_recovery sequence piece
  portEdge_map port :=
    (equation588CandidateLayerCutEdgeEquiv_portEdge sequence piece port).symm
  portAtom_map := equation588CandidateLayerCutPortEquiv_atom sequence piece
  portSide_map := equation588CandidateLayerCutPortEquiv_side sequence piece
  lineOfEdge_map := equation588CandidateLayerCutEdgeEquiv_owner sequence piece

/-- Among decorations of free nonempty cut ends, the retained mark set is
the unique one recovering every source form through the canonical edge map.
This is uniqueness given the source, not reconstruction from the cut alone. -/
theorem equation588CandidateLayerCut_marks_unique
    (marks : Finset (Cut).Edge)
    (free : ∀ edge ∈ marks, (Cut).edgeForm edge = .nonemptyEnd .free)
    (recovers : ∀ edge, (Piece).edgeForm
      (equation588CandidateLayerCutEdgeEquiv sequence piece edge) =
        ((Cut).withFixedEndMarks marks).edgeForm edge) :
    marks = equation588CandidateLayerCutConsumedFixedMarks sequence piece := by
  ext edge
  constructor
  · intro marked
    by_contra notCanonical
    have original := equation588CandidateLayerCut_sourceEdgeForm_recovery
      sequence piece edge
    have other := recovers edge
    simp only [RawIncidence.withFixedEndMarks, ite_eq_left marked] at other
    rw [ite_eq_right notCanonical, free edge marked] at original
    rw [other] at original
    cases original
  · intro canonical
    by_contra notMarked
    have original := equation588CandidateLayerCut_sourceEdgeForm_recovery
      sequence piece edge
    have other := recovers edge
    simp only [RawIncidence.withFixedEndMarks, ite_eq_right notMarked] at other
    rw [ite_eq_left canonical] at original
    rw [equation588CandidateLayerCut_consumedFixedMark_free
      sequence piece edge canonical] at other
    rw [other] at original
    cases original

end Boltzmann.HardSphere

end
