module

public import Boltzmann.HardSphere.Equation588CandidateLayerCutEmptyEdges
public import Boltzmann.HardSphere.Equation588CandidateSourceEdgeNodup
public import Boltzmann.Molecule.EdgeEquivOfPortKernel

/-!
# Complete edge-carrier recovery at one selected candidate layer

The actual cut retains each port's literal candidate edge. The already
proved fixed-piece port-target kernel then identifies its full port-edge
kernel with the selected source piece. Together with the complete actual
empty-edge equivalence this constructs the full edge equivalence, including
all parallel and zero-port edges. Port incidence and actual owners commute.

Source: Definition 3.1, complete printed pages 25--27, and the merge before
(5.88), complete pages 57--58. No statement here preserves nonempty-end
fixed/free status: a consumed fixed end is an independent unresolved issue
for the ordinary cut rule. No full cut isomorphism or source quotient
descent is inferred from these carrier and ownership results.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

private theorem cutPortEdge_naming_eq_iff (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds) (linkCount : ℕ)
    (first second : data.LayerPort layer) :
    (data.layerCutRawIncidence h layer linkCount).portEdge
        (data.layerCutPortEquivIdentity layer first) =
      (data.layerCutRawIncidence h layer linkCount).portEdge
        (data.layerCutPortEquivIdentity layer second) ↔
      data.incidence.portEdge first.1 = data.incidence.portEdge second.1 := by
  rw [data.layerCutRawIncidence_portEdge_naming,
    data.layerCutRawIncidence_portEdge_naming]
  erw [(data.layerCutEdgeEquivIdentity layer).injective.eq_iff]
  change Sum.inl _ = Sum.inl _ ↔ _
  rw [Sum.inl.injEq, Subtype.ext_iff]

variable {parameters : Proposition325Parameters}
variable {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
variable (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
variable (piece : PositiveCumulantLayerIndex ell.1)

/-- The full port-edge kernel of the actual cut is precisely local incidence. -/
theorem equation588CandidateLayerCut_portEdge_eq_iff
    (first second : ((equation588CandidateMoleculeData sequence).layerCutMoleculeData
      (equation588CandidateMoleculeData_wellFormed sequence)
      (equation588CandidatePieceLayer piece)).incidence.Port) :
    ((equation588CandidateMoleculeData sequence).layerCutMoleculeData
      (equation588CandidateMoleculeData_wellFormed sequence)
      (equation588CandidatePieceLayer piece)).incidence.portEdge first =
      ((equation588CandidateMoleculeData sequence).layerCutMoleculeData
        (equation588CandidateMoleculeData_wellFormed sequence)
        (equation588CandidatePieceLayer piece)).incidence.portEdge second ↔
      (sequence.pieces piece).1.data.incidence.portEdge
        (equation588CandidateLayerCutPortEquiv sequence piece first) =
      (sequence.pieces piece).1.data.incidence.portEdge
        (equation588CandidateLayerCutPortEquiv sequence piece second) := by
  obtain ⟨firstPort, rfl⟩ :=
    (equation588CandidateLayerCutPortEquiv sequence piece).symm.surjective first
  obtain ⟨secondPort, rfl⟩ :=
    (equation588CandidateLayerCutPortEquiv sequence piece).symm.surjective second
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply,
    equation588CandidateLayerCutPortEquiv_symm,
    equation588CandidateLayerCutPortEquiv_symm]
  change ((equation588CandidateMoleculeData sequence).layerCutRawIncidence
    (equation588CandidateMoleculeData_wellFormed sequence)
    (equation588CandidatePieceLayer piece)
    ((equation588CandidateMoleculeData sequence).layerCutInitialLinkCount
      (equation588CandidatePieceLayer piece))).portEdge _ = _ ↔ _
  erw [cutPortEdge_naming_eq_iff]
  change (equation588CandidateRawIncidence sequence).portEdge
      (equation588CandidateRawPort piece firstPort) =
    (equation588CandidateRawIncidence sequence).portEdge
      (equation588CandidateRawPort piece secondPort) ↔ _
  rw [equation588CandidateRawPort_edge, equation588CandidateRawPort_edge]
  exact equation588CandidateRawPortTargetEdge_eq_iff_localPortEdge_eq piece firstPort secondPort

/-- The complete actual cut edge carrier is equivalent to the selected piece. -/
def equation588CandidateLayerCutEdgeEquiv :
    ((equation588CandidateMoleculeData sequence).layerCutMoleculeData
      (equation588CandidateMoleculeData_wellFormed sequence)
      (equation588CandidatePieceLayer piece)).incidence.Edge ≃
        (sequence.pieces piece).1.data.incidence.Edge :=
  RawIncidence.edgeEquivOfPortKernelAndEmptyEdges _ _
    ((equation588CandidateMoleculeData sequence).layerCutMoleculeData_wellFormed
      (equation588CandidateMoleculeData_wellFormed sequence)
      (equation588CandidatePieceLayer piece)).linePathWellFormed
    (sequence.pieces piece).1.wellFormed.linePathWellFormed
    (equation588CandidateLayerCutPortEquiv sequence piece)
    (equation588CandidateLayerCut_portEdge_eq_iff sequence piece)
    (equation588CandidateLayerCutEmptyEdgeEquiv sequence piece)

/-- Every original port commutes with the same complete edge map. -/
theorem equation588CandidateLayerCutEdgeEquiv_portEdge
    (port : ((equation588CandidateMoleculeData sequence).layerCutMoleculeData
      (equation588CandidateMoleculeData_wellFormed sequence)
      (equation588CandidatePieceLayer piece)).incidence.Port) :
    equation588CandidateLayerCutEdgeEquiv sequence piece
      (((equation588CandidateMoleculeData sequence).layerCutMoleculeData
        (equation588CandidateMoleculeData_wellFormed sequence)
        (equation588CandidatePieceLayer piece)).incidence.portEdge port) =
      (sequence.pieces piece).1.data.incidence.portEdge
        (equation588CandidateLayerCutPortEquiv sequence piece port) :=
  RawIncidence.edgeEquivOfPortKernelAndEmptyEdges_portEdge _ _
    ((equation588CandidateMoleculeData sequence).layerCutMoleculeData_wellFormed
      (equation588CandidateMoleculeData_wellFormed sequence)
      (equation588CandidatePieceLayer piece)).linePathWellFormed
    (sequence.pieces piece).1.wellFormed.linePathWellFormed
    (equation588CandidateLayerCutPortEquiv sequence piece)
    (equation588CandidateLayerCut_portEdge_eq_iff sequence piece)
    (equation588CandidateLayerCutEmptyEdgeEquiv sequence piece) port

/-- On the complete empty branch the supplied exact empty map is retained. -/
theorem equation588CandidateLayerCutEdgeEquiv_empty
    (edge : {edge : ((equation588CandidateMoleculeData sequence).layerCutMoleculeData
      (equation588CandidateMoleculeData_wellFormed sequence)
      (equation588CandidatePieceLayer piece)).incidence.Edge //
      ((equation588CandidateMoleculeData sequence).layerCutMoleculeData
        (equation588CandidateMoleculeData_wellFormed sequence)
        (equation588CandidatePieceLayer piece)).incidence.edgeForm edge = .emptyEnd}) :
    equation588CandidateLayerCutEdgeEquiv sequence piece edge.1 =
      (equation588CandidateLayerCutEmptyEdgeEquiv sequence piece edge).1 :=
  RawIncidence.edgeEquivOfPortKernelAndEmptyEdges_empty _ _
    ((equation588CandidateMoleculeData sequence).layerCutMoleculeData_wellFormed
      (equation588CandidateMoleculeData_wellFormed sequence)
      (equation588CandidatePieceLayer piece)).linePathWellFormed
    (sequence.pieces piece).1.wellFormed.linePathWellFormed
    (equation588CandidateLayerCutPortEquiv sequence piece)
    (equation588CandidateLayerCut_portEdge_eq_iff sequence piece)
    (equation588CandidateLayerCutEmptyEdgeEquiv sequence piece) edge

/-- The actual owner of each port is recovered through the same line map. -/
theorem equation588CandidateLayerCutPortEquiv_owner
    (port : ((equation588CandidateMoleculeData sequence).layerCutMoleculeData
      (equation588CandidateMoleculeData_wellFormed sequence)
      (equation588CandidatePieceLayer piece)).incidence.Port) :
    (sequence.pieces piece).1.data.incidence.lineOfEdge
      ((sequence.pieces piece).1.data.incidence.portEdge
        (equation588CandidateLayerCutPortEquiv sequence piece port)) =
      equation588CandidateLayerCutLineEquiv sequence piece
        (((equation588CandidateMoleculeData sequence).layerCutMoleculeData
          (equation588CandidateMoleculeData_wellFormed sequence)
          (equation588CandidatePieceLayer piece)).incidence.lineOfEdge
          (((equation588CandidateMoleculeData sequence).layerCutMoleculeData
            (equation588CandidateMoleculeData_wellFormed sequence)
            (equation588CandidatePieceLayer piece)).incidence.portEdge port)) := by
  obtain ⟨sourcePort, rfl⟩ :=
    (equation588CandidateLayerCutPortEquiv sequence piece).symm.surjective port
  rw [Equiv.apply_symm_apply, equation588CandidateLayerCutPortEquiv_symm]
  apply (equation588CandidateLayerCutLineEquiv sequence piece).symm.injective
  rw [Equiv.symm_apply_apply, equation588CandidateLayerCutLineEquiv_symm]
  change _ = ((equation588CandidateMoleculeData sequence).layerCutRawIncidence
    (equation588CandidateMoleculeData_wellFormed sequence)
    (equation588CandidatePieceLayer piece)
    ((equation588CandidateMoleculeData sequence).layerCutInitialLinkCount
      (equation588CandidatePieceLayer piece))).lineOfEdge
    (((equation588CandidateMoleculeData sequence).layerCutRawIncidence
      (equation588CandidateMoleculeData_wellFormed sequence)
      (equation588CandidatePieceLayer piece)
      ((equation588CandidateMoleculeData sequence).layerCutInitialLinkCount
        (equation588CandidatePieceLayer piece))).portEdge _)
  rw [MoleculeData.layerCutRawIncidence_portEdge_naming,
    MoleculeData.layerCutRawIncidence_lineOfEdge_naming]
  apply congrArg ((equation588CandidateMoleculeData sequence).layerCutLineEquivIdentity
    (equation588CandidatePieceLayer piece))
  apply Subtype.ext
  change equation588PieceLineToCandidateRaw sequence piece
    ((sequence.pieces piece).1.data.incidence.lineOfEdge
      ((sequence.pieces piece).1.data.incidence.portEdge sourcePort)) =
      (equation588CandidateRawIncidence sequence).lineOfEdge
        ((equation588CandidateRawIncidence sequence).portEdge
          (equation588CandidateRawPort piece sourcePort))
  rw [equation588CandidateRawPort_edge, equation588CandidateRawPortTargetEdge_owner]
  rfl

/-- ALL actual edge owners commute, with empty and incident branches separate. -/
theorem equation588CandidateLayerCutEdgeEquiv_owner
    (edge : ((equation588CandidateMoleculeData sequence).layerCutMoleculeData
      (equation588CandidateMoleculeData_wellFormed sequence)
      (equation588CandidatePieceLayer piece)).incidence.Edge) :
    (sequence.pieces piece).1.data.incidence.lineOfEdge
        (equation588CandidateLayerCutEdgeEquiv sequence piece edge) =
      equation588CandidateLayerCutLineEquiv sequence piece
        (((equation588CandidateMoleculeData sequence).layerCutMoleculeData
          (equation588CandidateMoleculeData_wellFormed sequence)
          (equation588CandidatePieceLayer piece)).incidence.lineOfEdge edge) := by
  by_cases empty : ((equation588CandidateMoleculeData sequence).layerCutMoleculeData
      (equation588CandidateMoleculeData_wellFormed sequence)
      (equation588CandidatePieceLayer piece)).incidence.edgeForm edge = .emptyEnd
  · rw [equation588CandidateLayerCutEdgeEquiv_empty sequence piece ⟨edge, empty⟩]
    exact equation588CandidateLayerCutEmptyEdgeEquiv_owner sequence piece ⟨edge, empty⟩
  · obtain ⟨port, rfl⟩ := (RawIncidence.edge_ne_emptyEnd_iff_exists_port _
      ((equation588CandidateMoleculeData sequence).layerCutMoleculeData_wellFormed
        (equation588CandidateMoleculeData_wellFormed sequence)
        (equation588CandidatePieceLayer piece)).linePathWellFormed edge).mp empty
    rw [equation588CandidateLayerCutEdgeEquiv_portEdge]
    exact equation588CandidateLayerCutPortEquiv_owner sequence piece port

end

end Boltzmann.HardSphere
