module

public import Boltzmann.Estimates.Proposition72TruncationEdgeForms
public import Boltzmann.Molecule.InitialLinkEndpointIsomorphism

/-!
# Recover the complete original labeled truncation molecule

The actual coordinate equalities now recover every original carrier,
incidence map, complete edge form, physical layer, lifespan and initial
link endpoint. Only the terminal root-label graph supplies labels. No
whole-molecule reconstruction law is an input to this assembly.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section10
open Classical Boltzmann.HardSphere
noncomputable section
namespace RealScaleTruncationFClauses
variable {scales : RealScaleSequence} {Gamma : ℕ}
variable {ell : PositiveCumulantLayerIndex scales.layers} {M N : LabeledMolecule}
variable (source : Proposition72LayeredCodeGeometry ell M)
variable (codes : PositiveCumulantLayerIndex ell.1 → Proposition72RealizedIncidenceCode)
variable (same : ∀ k, proposition72ActualCutIncidenceCode M (source.physicalLayer k) = (codes k).1)
variable (target : Proposition72LayeredCodeGeometry ell N)
variable (sameTarget : ∀ k, proposition72ActualCutIncidenceCode N (target.physicalLayer k) = (codes k).1)
variable (sameLinks : ∀ k, ((codeFiber source) codes same k).links = ((codeFiber target) codes sameTarget k).links)
variable (sameRoots : ∀ k, ((codeFiber source) codes same k).roots = ((codeFiber target) codes sameTarget k).roots)
variable (graphs : ∀ (previous current : PositiveCumulantLayerIndex ell.1)
  (adjacent : previous.1 + 1 = current.1),
  (codeMatchingGraph source) codes same previous current adjacent =
    (codeMatchingGraph target) codes sameTarget previous current adjacent)

/-- Full original raw incidence is recovered from actual common cut and
matching coordinates, including every edge and its complete form. -/
def codeRawIso : RawIncidenceIso M.data.incidence N.data.incidence where
  atomEquiv := (codeAtomEquiv source) codes same target sameTarget sameLinks sameRoots
  edgeEquiv := (codeEdgeEquiv source) codes same target sameTarget sameLinks sameRoots graphs
  portEquiv := (codePortEquiv source) codes same target sameTarget sameLinks sameRoots
  lineEquiv := (codeLineEquiv source) codes same target sameTarget graphs
  linkEquiv := (codeLinkEquiv source) codes same target sameTarget sameLinks sameRoots
  atomKind_map := (codeAtomEquiv_kind source) codes same target sameTarget sameLinks sameRoots
  edgeForm_map := (codeEdgeEquiv_form source) codes same target sameTarget sameLinks sameRoots graphs
  portEdge_map := (codeEdgeEquiv_portEdge source) codes same target sameTarget sameLinks sameRoots graphs
  portAtom_map := (codePortEquiv_atom source) codes same target sameTarget sameLinks sameRoots
  portSide_map := (codePortEquiv_side source) codes same target sameTarget sameLinks sameRoots
  lineOfEdge_map := (codeEdgeEquiv_owner source) codes same target sameTarget sameLinks sameRoots graphs

/-- The actual original molecule structure, not an auxiliary local quotient,
is recovered with absolute physical layers and exact finish constructors. -/
def codeMoleculeIso : MoleculeDataIso M.data N.data where
  incidenceIso := (codeRawIso source) codes same target sameTarget sameLinks sameRoots graphs
  bounds_eq := by
    have low := source.lowest.trans target.lowest.symm
    have high := source.highest.trans target.highest.symm
    cases old : M.data.layers.bounds
    cases new : N.data.layers.bounds
    rw [old, new] at low high
    congr
  atomLayer_map := (codeAtomEquiv_layer source) codes same target sameTarget sameLinks sameRoots
  startLayer_map := (codeLineEquiv_start source) codes same target sameTarget sameLinks sameRoots graphs
  finishLayer_map := (codeLineEquiv_finish source) codes same target sameTarget sameLinks sameRoots graphs
  linkEnds_map link :=
    (((codeRawIso source) codes same target sameTarget sameLinks sameRoots graphs).linkEnds_map_iff_linkLines_map
      M.data.links N.data.links M.wellFormed.lineEndWellFormed N.wellFormed.lineEndWellFormed link).mpr
      ((codeLinkEquiv_pair source) codes same target sameTarget sameLinks sameRoots graphs link)

/-- Equality of the actual full coordinates gives the original Definition
3.3 labeled isomorphism, with equality of labels only on original roots. -/
def codeLabeledIso
    (sameTerminalLabels : ((codeFiber source) codes same (proposition72LastLayer ell)).rootLabelGraph =
      ((codeFiber target) codes sameTarget (proposition72LastLayer ell)).rootLabelGraph) :
    LabeledMoleculeIso M N where
  dataIso := (codeMoleculeIso source) codes same target sameTarget sameLinks sameRoots graphs
  rootLabel_map := (codeLineEquiv_rootLabel source) codes same target sameTarget sameLinks sameRoots graphs
    sameTerminalLabels

end RealScaleTruncationFClauses
end
end Boltzmann.Molecule.Section10
