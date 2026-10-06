module

public import Boltzmann.HardSphere.Equation588CandidateLayerCutEdgeForms
public import Boltzmann.HardSphere.Equation588CandidateLayerCutLayersLabels
public import Boltzmann.HardSphere.Equation588CandidateLayerCutInitialLinks
public import Boltzmann.Molecule.InitialLinkEndpointIsomorphism
public import Boltzmann.Molecule.PhysicalLabelIsomorphism

/-!
# Exact selected-cut recovery under the displayed consumed-end condition

For an arbitrary representative sequence, the actual candidate's selected
temporal cut recovers the COMPLETE selected source piece when every consumed
source edge at that piece is a free nonempty end. This is the only extra
structural condition. It is a literal condition on actual consumed source
edges, not an assumed edge-form square, target isomorphism, or blanket
fullness. All five raw carriers, all six stored incidence fields, complete
physical bounds and finish constructors, and every unordered initial-link
BOTTOM-END pair are transported through the independently proved maps.

Preservation of all physical labels additionally retains the explicit
inherited-label kernel. Neither that kernel nor the consumed-end condition
is asserted for arbitrary sequences. No source-class independence, cut
qualification, quotient-class inverse, or summation identity is concluded.

Source: complete Definitions 3.1--3.3, printed pages 25--27; Definition 5.7
and its context, pages 38--43; the merge (5.87)--(5.88), pages 57--58; and
the ordinary submolecule rule Definition 8.1(3), pages 67--68, of the locked
paper. The ordinary submolecule makes new crossing boundaries free, so an
original consumed fixed end cannot be silently restored by that operation.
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
variable (hfree : ∀ edge : (sequence.pieces piece).1.data.incidence.Edge,
  Equation588TaggedEdgeConsumed (sequence := sequence) ⟨piece, edge⟩ →
    (sequence.pieces piece).1.data.incidence.edgeForm edge = .nonemptyEnd .free)

/-- All five raw carrier equivalences and all six raw fields assemble
under precisely the displayed local consumed-end condition. -/
def equation588CandidateLayerCutRawIncidenceIsoOfConsumedFree :
    RawIncidenceIso
      (((equation588CandidateMoleculeData sequence).layerCutMoleculeData
        (equation588CandidateMoleculeData_wellFormed sequence)
        (equation588CandidatePieceLayer piece)).incidence)
      (sequence.pieces piece).1.data.incidence where
  atomEquiv := equation588CandidateLayerCutAtomEquiv sequence piece
  edgeEquiv := equation588CandidateLayerCutEdgeEquiv sequence piece
  portEquiv := equation588CandidateLayerCutPortEquiv sequence piece
  lineEquiv := equation588CandidateLayerCutLineEquiv sequence piece
  linkEquiv := equation588CandidateLayerCutLinkEquiv sequence piece
  atomKind_map := equation588CandidateLayerCutAtomEquiv_kind sequence piece
  edgeForm_map := equation588CandidateLayerCutEdgeEquiv_form_of_consumedFree
    sequence piece hfree
  portEdge_map port :=
    (equation588CandidateLayerCutEdgeEquiv_portEdge sequence piece port).symm
  portAtom_map := equation588CandidateLayerCutPortEquiv_atom sequence piece
  portSide_map := equation588CandidateLayerCutPortEquiv_side sequence piece
  lineOfEdge_map := equation588CandidateLayerCutEdgeEquiv_owner sequence piece

/-- Complete stored data are recovered, including exact physical/root
finish constructors and every literal unordered initial-link bottom-end pair. -/
def equation588CandidateLayerCutMoleculeDataIsoOfConsumedFree :
    MoleculeDataIso
      ((equation588CandidateMoleculeData sequence).layerCutMoleculeData
        (equation588CandidateMoleculeData_wellFormed sequence)
        (equation588CandidatePieceLayer piece))
      (sequence.pieces piece).1.data where
  incidenceIso := equation588CandidateLayerCutRawIncidenceIsoOfConsumedFree
    sequence piece hfree
  bounds_eq := equation588CandidateLayerCut_bounds sequence piece
  atomLayer_map := equation588CandidateLayerCut_atomLayer sequence piece
  startLayer_map := equation588CandidateLayerCut_startLayer sequence piece
  finishLayer_map := equation588CandidateLayerCut_finishLayer sequence piece
  linkEnds_map link :=
    (RawIncidenceIso.linkEnds_map_iff_linkLines_map
      (equation588CandidateLayerCutRawIncidenceIsoOfConsumedFree sequence piece hfree)
      ((equation588CandidateMoleculeData sequence).layerCutMoleculeData
        (equation588CandidateMoleculeData_wellFormed sequence)
        (equation588CandidatePieceLayer piece)).links
      (sequence.pieces piece).1.data.links
      ((equation588CandidateMoleculeData sequence).layerCutMoleculeData_wellFormed
        (equation588CandidateMoleculeData_wellFormed sequence)
        (equation588CandidatePieceLayer piece)).lineEndWellFormed
      (sequence.pieces piece).1.wellFormed.lineEndWellFormed link).mpr
        (equation588CandidateLayerCut_linkLines sequence piece link)

/-- The data isomorphism retains the exact independently constructed raw maps. -/
@[simp] theorem equation588CandidateLayerCutMoleculeDataIsoOfConsumedFree_incidenceIso :
    (equation588CandidateLayerCutMoleculeDataIsoOfConsumedFree
      sequence piece hfree).incidenceIso =
        equation588CandidateLayerCutRawIncidenceIsoOfConsumedFree
          sequence piece hfree := rfl

variable (hkernel : Equation588InheritedLabelKernelExact sequence)

/-- Every physical label is preserved when its existing exact kernel is
provided explicitly, in addition to the local consumed-end condition. -/
def equation588CandidateLayerCutPhysicalLabeledMoleculeIsoOfConsumedFree :
    PhysicalLabeledMoleculeIso
      ((equation588CandidateLabeledMolecule sequence hkernel).layerCut
        (equation588CandidatePieceLayer piece))
      (sequence.pieces piece).1 where
  dataIso := equation588CandidateLayerCutMoleculeDataIsoOfConsumedFree
    sequence piece hfree
  label_map := equation588CandidateLayerCut_label sequence piece hkernel

/-- Physical-label recovery keeps the same complete stored data map. -/
@[simp] theorem equation588CandidateLayerCutPhysicalLabeledMoleculeIsoOfConsumedFree_dataIso :
    (equation588CandidateLayerCutPhysicalLabeledMoleculeIsoOfConsumedFree
      sequence piece hfree hkernel).dataIso =
        equation588CandidateLayerCutMoleculeDataIsoOfConsumedFree
          sequence piece hfree := rfl

/-- Forgetting only non-root label preservation yields the original
Definition-3.3 isomorphism under the SAME two displayed source premises. -/
def equation588CandidateLayerCutLabeledMoleculeIsoOfConsumedFree :
    LabeledMoleculeIso
      ((equation588CandidateLabeledMolecule sequence hkernel).layerCut
        (equation588CandidatePieceLayer piece))
      (sequence.pieces piece).1 :=
  (equation588CandidateLayerCutPhysicalLabeledMoleculeIsoOfConsumedFree
    sequence piece hfree hkernel).toLabeledMoleculeIso

end

end Boltzmann.HardSphere
