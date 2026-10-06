module

public import Boltzmann.Estimates.Proposition72TruncationPortEdgeKernel
public import Boltzmann.Molecule.EdgeEquivOfPortKernel

/-!
# Complete original raw-edge recovery for truncation codes

The now proved complete port-edge kernel and complete original empty-edge
bijection discharge the existing general edge-recovery construction.
Every original edge, its exact incident-port fiber and owner are retained.
Fixed/free form preservation is the next separate step.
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

/-- ALL original edges are recovered from the proved actual code kernel
and empty branch. No edge bijection or kernel is an additional input. -/
def codeEdgeEquiv : M.data.incidence.Edge ≃ N.data.incidence.Edge :=
  RawIncidence.edgeEquivOfPortKernelAndEmptyEdges M.data.incidence N.data.incidence
    M.wellFormed.linePathWellFormed N.wellFormed.linePathWellFormed
    ((codePortEquiv source) codes same target sameTarget sameLinks sameRoots)
    ((codePortEquiv_edgeEq_iff source) codes same target sameTarget sameLinks sameRoots graphs)
    ((codeEmptyEdgeEquiv source) codes same target sameTarget sameLinks sameRoots graphs)

/-- The complete edge and port maps commute on every original port. -/
theorem codeEdgeEquiv_portEdge (port : M.data.incidence.Port) :
    N.data.incidence.portEdge ((codePortEquiv source) codes same target sameTarget sameLinks sameRoots port) =
      (codeEdgeEquiv source) codes same target sameTarget sameLinks sameRoots graphs (M.data.incidence.portEdge port) :=
  (RawIncidence.edgeEquivOfPortKernelAndEmptyEdges_portEdge M.data.incidence N.data.incidence
    M.wellFormed.linePathWellFormed N.wellFormed.linePathWellFormed
    ((codePortEquiv source) codes same target sameTarget sameLinks sameRoots)
    ((codePortEquiv_edgeEq_iff source) codes same target sameTarget sameLinks sameRoots graphs)
    ((codeEmptyEdgeEquiv source) codes same target sameTarget sameLinks sameRoots graphs) port).symm

/-- Every empty original edge uses the exact already recovered empty edge. -/
theorem codeEdgeEquiv_empty
    (edge : {edge : M.data.incidence.Edge // M.data.incidence.edgeForm edge = .emptyEnd}) :
    (codeEdgeEquiv source) codes same target sameTarget sameLinks sameRoots graphs edge.1 =
      ((codeEmptyEdgeEquiv source) codes same target sameTarget sameLinks sameRoots graphs edge).1 :=
  RawIncidence.edgeEquivOfPortKernelAndEmptyEdges_empty M.data.incidence N.data.incidence
    M.wellFormed.linePathWellFormed N.wellFormed.linePathWellFormed
    ((codePortEquiv source) codes same target sameTarget sameLinks sameRoots)
    ((codePortEquiv_edgeEq_iff source) codes same target sameTarget sameLinks sameRoots graphs)
    ((codeEmptyEdgeEquiv source) codes same target sameTarget sameLinks sameRoots graphs) edge

/-- The original owner square holds on every edge, including port-free
empty edges whose owner cannot be recovered from an incident port. -/
theorem codeEdgeEquiv_owner (edge : M.data.incidence.Edge) :
    N.data.incidence.lineOfEdge
      ((codeEdgeEquiv source) codes same target sameTarget sameLinks sameRoots graphs edge) =
    (codeLineEquiv source) codes same target sameTarget graphs (M.data.incidence.lineOfEdge edge) := by
  by_cases empty : M.data.incidence.edgeForm edge = .emptyEnd
  · rw [(codeEdgeEquiv_empty source) codes same target sameTarget sameLinks sameRoots graphs ⟨edge, empty⟩]
    exact (codeEmptyEdgeEquiv_owner source) codes same target sameTarget sameLinks sameRoots graphs ⟨edge, empty⟩
  · obtain ⟨port, rfl⟩ := (M.data.incidence.edge_ne_emptyEnd_iff_exists_port M.wellFormed.linePathWellFormed edge).mp empty
    rw [← (codeEdgeEquiv_portEdge source)]
    exact ((codePortEquiv_owner source) codes same target sameTarget sameLinks sameRoots graphs port).symm

/-- Every individual original edge has its full incident-port fiber
recovered bijectively, rather than only the total number of ports. -/
def codeEdgePortFiberEquiv (edge : M.data.incidence.Edge) :
    {port : M.data.incidence.Port // port ∈ M.data.incidence.portsOfEdge edge} ≃
      {port : N.data.incidence.Port // port ∈ N.data.incidence.portsOfEdge
        ((codeEdgeEquiv source) codes same target sameTarget sameLinks sameRoots graphs edge)} :=
  ((codePortEquiv source) codes same target sameTarget sameLinks sameRoots).subtypeEquiv fun port => by
    rw [M.data.incidence.mem_portsOfEdge, N.data.incidence.mem_portsOfEdge, (codeEdgeEquiv_portEdge source)]
    exact ((codeEdgeEquiv source) codes same target sameTarget sameLinks sameRoots graphs).injective.eq_iff.symm

/-- The pointwise arity equality follows from that genuine fiber bijection. -/
theorem codeEdgeEquiv_ports_card (edge : M.data.incidence.Edge) :
    (N.data.incidence.portsOfEdge
      ((codeEdgeEquiv source) codes same target sameTarget sameLinks sameRoots graphs edge)).card =
    (M.data.incidence.portsOfEdge edge).card := by
  rw [← Fintype.card_coe, ← Fintype.card_coe]
  exact (Fintype.card_congr
    ((codeEdgePortFiberEquiv source) codes same target sameTarget sameLinks sameRoots graphs edge)).symm

end RealScaleTruncationFClauses
end
end Boltzmann.Molecule.Section10
