module

public import Boltzmann.Molecule.FixedEndMarkEndpoints

/-!
# Complete molecule-data recovery with retained fixed-boundary marks

Source: Definitions 3.1--3.3, pages 25--27; the merge (5.87)--(5.94)
and Figure 11, pages 57--59; and Definition 8.1(3), pages 67--68 of the
locked paper. This decoder extends the exact marked raw-incidence bridge.

The restored data retain the ACTUAL cut's layer assignments and unordered
initial-link endpoints, transported by the identity-on-edge bottom-end
equivalence. No layer or link field is copied from the source piece to
manufacture an isomorphism. The source's well-formedness first transports
only the raw unique-line-end certificate; complete well-formedness follows
after proving every data square, so the construction is not circular.

All stored data recover without a consumed-free premise. Physical labels
are retained from the actual labeled cut under the existing explicit
inherited-label kernel. These are local marked reconstruction statements,
not recovery from the unmarked cut, global quotient descent, trajectory
realization, support identities, or the weighted equation (5.88).
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

variable {parameters : Proposition325Parameters}
variable {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
variable (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
variable (piece : PositiveCumulantLayerIndex ell.1)

local notation "CutData" => MoleculeData.layerCutMoleculeData
  (equation588CandidateMoleculeData sequence)
  (equation588CandidateMoleculeData_wellFormed sequence)
  (equation588CandidatePieceLayer piece)

/-- Decode complete stored data from the actual ordinary cut plus the
retained fixed-end marks. All layer fields and link endpoint pairs are the
actual cut's, with only the necessary bottom-end subtype transport. -/
def equation588CandidateLayerCutRestoredMoleculeData : MoleculeData where
  incidence := equation588CandidateLayerCutRestoredRawIncidence sequence piece
  layers :=
    { bounds := (CutData).layers.bounds
      atomLayer := (CutData).layers.atomLayer
      startLayer := (CutData).layers.startLayer
      finishLayer := (CutData).layers.finishLayer }
  links := (CutData).links.withFixedEndMarks
    (equation588CandidateLayerCutConsumedFixedMarks sequence piece)
    (equation588CandidateLayerCut_consumedFixedMark_free sequence piece)

/-- Unique ends for the restored raw data follow from the already-proved
raw isomorphism; no complete-data well-formedness is assumed here. -/
theorem equation588CandidateLayerCutRestored_lineEndWellFormed :
    (equation588CandidateLayerCutRestoredMoleculeData sequence piece).incidence.LineEndWellFormed :=
  (equation588CandidateLayerCutRestoredRawIncidenceIso sequence piece).symm.lineEndWellFormed
    (sequence.pieces piece).1.wellFormed.lineEndWellFormed

/-- Endpoint repair retains the exact actual cut line pair at every link,
including diagonal pairs and the full unchanged link identity carrier. -/
theorem equation588CandidateLayerCutRestored_linkLines
    (link : (CutData).incidence.Link) :
    (equation588CandidateLayerCutRestoredMoleculeData sequence piece).links.linkLines
        (equation588CandidateLayerCutRestored_lineEndWellFormed sequence piece) link =
      (CutData).links.linkLines
        ((equation588CandidateMoleculeData sequence).layerCutMoleculeData_wellFormed
          (equation588CandidateMoleculeData_wellFormed sequence)
          (equation588CandidatePieceLayer piece)).lineEndWellFormed link := by
  exact InitialLinkData.linkLines_withFixedEndMarks (CutData).links
    (equation588CandidateLayerCutConsumedFixedMarks sequence piece)
    (equation588CandidateLayerCut_consumedFixedMark_free sequence piece)
    ((equation588CandidateMoleculeData sequence).layerCutMoleculeData_wellFormed
      (equation588CandidateMoleculeData_wellFormed sequence)
      (equation588CandidatePieceLayer piece)).lineEndWellFormed
    (equation588CandidateLayerCutRestored_lineEndWellFormed sequence piece) link

/-- Every stored layer, exact finish constructor and unordered bottom-end
link pair is recovered through the existing complete raw maps. -/
def equation588CandidateLayerCutRestoredMoleculeDataIso :
    MoleculeDataIso (equation588CandidateLayerCutRestoredMoleculeData sequence piece)
      (sequence.pieces piece).1.data where
  incidenceIso := equation588CandidateLayerCutRestoredRawIncidenceIso sequence piece
  bounds_eq := equation588CandidateLayerCut_bounds sequence piece
  atomLayer_map := equation588CandidateLayerCut_atomLayer sequence piece
  startLayer_map := equation588CandidateLayerCut_startLayer sequence piece
  finishLayer_map := equation588CandidateLayerCut_finishLayer sequence piece
  linkEnds_map link := by
    apply (RawIncidenceIso.linkEnds_map_iff_linkLines_map
      (equation588CandidateLayerCutRestoredRawIncidenceIso sequence piece)
      (equation588CandidateLayerCutRestoredMoleculeData sequence piece).links
      (sequence.pieces piece).1.data.links
      (equation588CandidateLayerCutRestored_lineEndWellFormed sequence piece)
      (sequence.pieces piece).1.wellFormed.lineEndWellFormed link).mpr
    erw [equation588CandidateLayerCutRestored_linkLines]
    exact equation588CandidateLayerCut_linkLines sequence piece link

/-- The marked decoder is a genuinely well-formed molecule, proved only
after assembling the complete data isomorphism. -/
theorem equation588CandidateLayerCutRestoredMoleculeData_wellFormed :
    (equation588CandidateLayerCutRestoredMoleculeData sequence piece).WellFormed :=
  (equation588CandidateLayerCutRestoredMoleculeDataIso sequence piece).symm.wellFormed
    (sequence.pieces piece).1.wellFormed

variable (hkernel : Equation588InheritedLabelKernelExact sequence)

/-- The marked decoder keeps the actual cut's physical labeling unchanged.
Only the previously required inherited-label kernel is supplied. -/
def equation588CandidateLayerCutRestoredLabeledMolecule : LabeledMolecule where
  data := equation588CandidateLayerCutRestoredMoleculeData sequence piece
  wellFormed := equation588CandidateLayerCutRestoredMoleculeData_wellFormed sequence piece
  labels := ⟨((equation588CandidateLabeledMolecule sequence hkernel).layerCut
    (equation588CandidatePieceLayer piece)).labels.toEmbedding⟩

/-- All source physical labels as well as complete stored data recover from
the marked cut under precisely the existing inherited-label kernel. -/
def equation588CandidateLayerCutRestoredPhysicalLabeledMoleculeIso :
    PhysicalLabeledMoleculeIso
      (equation588CandidateLayerCutRestoredLabeledMolecule sequence piece hkernel)
      (sequence.pieces piece).1 where
  dataIso := equation588CandidateLayerCutRestoredMoleculeDataIso sequence piece
  label_map := equation588CandidateLayerCut_label sequence piece hkernel

/-- Forgetting only non-root label preservation yields the exact original
Definition-3.3 equivalence for the marked decoder, under the same kernel. -/
theorem equation588CandidateLayerCutRestored_labeledMoleculeEquivalent :
    LabeledMoleculeEquivalent
      (equation588CandidateLayerCutRestoredLabeledMolecule sequence piece hkernel)
      (sequence.pieces piece).1 :=
  (equation588CandidateLayerCutRestoredPhysicalLabeledMoleculeIso
    sequence piece hkernel).labeledMoleculeEquivalent

end

end Boltzmann.HardSphere
