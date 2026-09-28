import Boltzmann.Estimates.Proposition72TruncationEdgeForms
import Boltzmann.Molecule.InitialLinkEndpointIsomorphism

/-!
# Recover the complete original labeled truncation molecule

The actual coordinate equalities now recover every original carrier,
incidence map, complete edge form, physical layer, lifespan and initial
link endpoint. Only the terminal root-label graph supplies labels. No
whole-molecule reconstruction law is an input to this assembly.
-/
set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section10
open Classical Boltzmann.HardSphere
noncomputable section
namespace RealScaleTruncationFClauses
variable {scales : RealScaleSequence} {Gamma : ℕ}
variable {ell : PositiveCumulantLayerIndex scales.layers} {M N : LabeledMolecule}
variable (source : RealScaleTruncationFClauses scales Gamma ell M)
variable (codes : PositiveCumulantLayerIndex ell.1 → Proposition72RealizedIncidenceCode)
variable (same : ∀ k, proposition72ActualCutIncidenceCode M (source.physicalLayer k) = (codes k).1)
variable (target : RealScaleTruncationFClauses scales Gamma ell N)
variable (sameTarget : ∀ k, proposition72ActualCutIncidenceCode N (target.physicalLayer k) = (codes k).1)
variable (sameLinks : ∀ k, (source.codeFiber codes same k).links = (target.codeFiber codes sameTarget k).links)
variable (sameRoots : ∀ k, (source.codeFiber codes same k).roots = (target.codeFiber codes sameTarget k).roots)
variable (graphs : ∀ (previous current : PositiveCumulantLayerIndex ell.1)
  (adjacent : previous.1 + 1 = current.1),
  source.codeMatchingGraph codes same previous current adjacent =
    target.codeMatchingGraph codes sameTarget previous current adjacent)

/-- Full original raw incidence is recovered from actual common cut and
matching coordinates, including every edge and its complete form. -/
def codeRawIso : RawIncidenceIso M.data.incidence N.data.incidence where
  atomEquiv := source.codeAtomEquiv codes same target sameTarget sameLinks sameRoots
  edgeEquiv := source.codeEdgeEquiv codes same target sameTarget sameLinks sameRoots graphs
  portEquiv := source.codePortEquiv codes same target sameTarget sameLinks sameRoots
  lineEquiv := source.codeLineEquiv codes same target sameTarget graphs
  linkEquiv := source.codeLinkEquiv codes same target sameTarget sameLinks sameRoots
  atomKind_map := source.codeAtomEquiv_kind codes same target sameTarget sameLinks sameRoots
  edgeForm_map := source.codeEdgeEquiv_form codes same target sameTarget sameLinks sameRoots graphs
  portEdge_map := source.codeEdgeEquiv_portEdge codes same target sameTarget sameLinks sameRoots graphs
  portAtom_map := source.codePortEquiv_atom codes same target sameTarget sameLinks sameRoots
  portSide_map := source.codePortEquiv_side codes same target sameTarget sameLinks sameRoots
  lineOfEdge_map := source.codeEdgeEquiv_owner codes same target sameTarget sameLinks sameRoots graphs

/-- The actual original molecule structure, not an auxiliary local quotient,
is recovered with absolute physical layers and exact finish constructors. -/
def codeMoleculeIso : MoleculeDataIso M.data N.data where
  incidenceIso := source.codeRawIso codes same target sameTarget sameLinks sameRoots graphs
  bounds_eq := by
    have low := source.lowest.trans target.lowest.symm
    have high := source.highest.trans target.highest.symm
    cases old : M.data.layers.bounds
    cases new : N.data.layers.bounds
    rw [old, new] at low high
    congr
  atomLayer_map := source.codeAtomEquiv_layer codes same target sameTarget sameLinks sameRoots
  startLayer_map := source.codeLineEquiv_start codes same target sameTarget sameLinks sameRoots graphs
  finishLayer_map := source.codeLineEquiv_finish codes same target sameTarget sameLinks sameRoots graphs
  linkEnds_map link :=
    ((source.codeRawIso codes same target sameTarget sameLinks sameRoots graphs).linkEnds_map_iff_linkLines_map
      M.data.links N.data.links M.wellFormed.lineEndWellFormed N.wellFormed.lineEndWellFormed link).mpr
      (source.codeLinkEquiv_pair codes same target sameTarget sameLinks sameRoots graphs link)

/-- Equality of the actual full coordinates gives the original Definition
3.3 labeled isomorphism, with equality of labels only on original roots. -/
def codeLabeledIso
    (sameTerminalLabels : (source.codeFiber codes same (proposition72LastLayer ell)).rootLabelGraph =
      (target.codeFiber codes sameTarget (proposition72LastLayer ell)).rootLabelGraph) :
    LabeledMoleculeIso M N where
  dataIso := source.codeMoleculeIso codes same target sameTarget sameLinks sameRoots graphs
  rootLabel_map := source.codeLineEquiv_rootLabel codes same target sameTarget sameLinks sameRoots graphs
    sameTerminalLabels

end RealScaleTruncationFClauses
end
end Boltzmann.Molecule.Section10
