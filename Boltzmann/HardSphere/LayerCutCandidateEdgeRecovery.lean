module

public import Boltzmann.HardSphere.LayerCutReversePortEdgeKernel
public import Boltzmann.HardSphere.LayerCutCandidateEmptyEdges
public import Boltzmann.HardSphere.LayerCutCandidatePortOwner
public import Boltzmann.Molecule.EdgeEquivOfPortKernel

/-!
# Complete source-derived edge recovery for the actual cut candidate

The complete actual raw-port kernel and actual empty-edge equivalence now
discharge the general edge-recovery construction. Every edge is included,
and the resulting full edge and port maps commute. Restricting the complete
port map to each individual actual edge gives a genuine port-fiber
equivalence; its cardinality equality is pointwise and never inferred from
a total count. The raw owner square also includes the zero-port empty branch.

Source: Definition 3.1(1b),(1c),(2), printed pages 25--27, and the exact
layer merge (5.87)--(5.88), pages 57--58. No kernel, edge equivalence or
port-fiber premise is added to the original qualifying representative.
Full edge-form preservation, including fixed/free status, is still separate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

variable (parameters : Proposition325Parameters)
variable (ell : PositiveCumulantLayerIndex parameters.L)
variable (M : LabeledMolecule)
variable (representative : MoleculeData.ExactIsFRepresentative (parameters.fParameters ell) M)

/-- ALL actual candidate edges recover ALL original raw edges; both kernel
directions and the complete empty-edge branch are genuinely source-derived. -/
def layerCutCandidateRawEdgeEquiv :
    (equation588CandidateRawIncidence
      (layerCutExactRegularSequence parameters ell M representative)).Edge ≃ M.data.incidence.Edge :=
  RawIncidence.edgeEquivOfPortKernelAndEmptyEdges
    (equation588CandidateRawIncidence
      (layerCutExactRegularSequence parameters ell M representative)) M.data.incidence
    (equation588CandidateRawIncidence_linePathWellFormed
      (layerCutExactRegularSequence parameters ell M representative)) M.wellFormed.linePathWellFormed
    (layerCutCandidateRawPortEquiv parameters ell M representative)
    (layerCutCandidate_portEdge_eq_iff_originalPortEdge_eq parameters ell M representative)
    (layerCutCandidateEmptyEdgeEquivOriginal parameters ell M representative)

/-- The complete actual raw edge and port maps commute pointwise. -/
theorem layerCutCandidateRawEdgeEquiv_portEdge
    (port : (equation588CandidateRawIncidence
      (layerCutExactRegularSequence parameters ell M representative)).Port) :
    M.data.incidence.portEdge
        (layerCutCandidateRawPortEquiv parameters ell M representative port) =
      layerCutCandidateRawEdgeEquiv parameters ell M representative
        ((equation588CandidateRawIncidence
          (layerCutExactRegularSequence parameters ell M representative)).portEdge port) :=
  (RawIncidence.edgeEquivOfPortKernelAndEmptyEdges_portEdge
    (equation588CandidateRawIncidence
      (layerCutExactRegularSequence parameters ell M representative)) M.data.incidence
    (equation588CandidateRawIncidence_linePathWellFormed
      (layerCutExactRegularSequence parameters ell M representative)) M.wellFormed.linePathWellFormed
    (layerCutCandidateRawPortEquiv parameters ell M representative)
    (layerCutCandidate_portEdge_eq_iff_originalPortEdge_eq parameters ell M representative)
    (layerCutCandidateEmptyEdgeEquivOriginal parameters ell M representative) port).symm

/-- Every zero-port edge uses exactly the established whole empty-edge map. -/
theorem layerCutCandidateRawEdgeEquiv_empty
    (edge : {edge : (equation588CandidateRawIncidence
        (layerCutExactRegularSequence parameters ell M representative)).Edge //
      (equation588CandidateRawIncidence
        (layerCutExactRegularSequence parameters ell M representative)).edgeForm edge = .emptyEnd}) :
    layerCutCandidateRawEdgeEquiv parameters ell M representative edge.1 =
      (layerCutCandidateEmptyEdgeEquivOriginal parameters ell M representative edge).1 :=
  RawIncidence.edgeEquivOfPortKernelAndEmptyEdges_empty
    (equation588CandidateRawIncidence
      (layerCutExactRegularSequence parameters ell M representative)) M.data.incidence
    (equation588CandidateRawIncidence_linePathWellFormed
      (layerCutExactRegularSequence parameters ell M representative)) M.wellFormed.linePathWellFormed
    (layerCutCandidateRawPortEquiv parameters ell M representative)
    (layerCutCandidate_portEdge_eq_iff_originalPortEdge_eq parameters ell M representative)
    (layerCutCandidateEmptyEdgeEquivOriginal parameters ell M representative) edge

/-- Restriction of the complete actual port map gives BOTH directions of
the port fiber over each individual actual edge. -/
def layerCutCandidateEdgePortFiberEquiv
    (edge : (equation588CandidateRawIncidence
      (layerCutExactRegularSequence parameters ell M representative)).Edge) :
    {port : (equation588CandidateRawIncidence
        (layerCutExactRegularSequence parameters ell M representative)).Port //
      port ∈ (equation588CandidateRawIncidence
        (layerCutExactRegularSequence parameters ell M representative)).portsOfEdge edge} ≃
    {port : M.data.incidence.Port // port ∈ M.data.incidence.portsOfEdge
      (layerCutCandidateRawEdgeEquiv parameters ell M representative edge)} :=
  (layerCutCandidateRawPortEquiv parameters ell M representative).subtypeEquiv fun port => by
    rw [(equation588CandidateRawIncidence
      (layerCutExactRegularSequence parameters ell M representative)).mem_portsOfEdge,
      M.data.incidence.mem_portsOfEdge, layerCutCandidateRawEdgeEquiv_portEdge]
    exact (layerCutCandidateRawEdgeEquiv parameters ell M representative).injective.eq_iff.symm

/-- The cardinality equality is derived from this edge's complete port-fiber
equivalence, not from any equality of total edge or port counts. -/
theorem layerCutCandidate_portsOfEdge_card
    (edge : (equation588CandidateRawIncidence
      (layerCutExactRegularSequence parameters ell M representative)).Edge) :
    (M.data.incidence.portsOfEdge
      (layerCutCandidateRawEdgeEquiv parameters ell M representative edge)).card =
      ((equation588CandidateRawIncidence
        (layerCutExactRegularSequence parameters ell M representative)).portsOfEdge edge).card := by
  rw [← Fintype.card_coe, ← Fintype.card_coe]
  exact (Fintype.card_congr
    (layerCutCandidateEdgePortFiberEquiv parameters ell M representative edge)).symm

/-- The full raw owner square holds on every edge, including empty edges
that cannot be represented by an incident port. -/
theorem layerCutCandidateRawEdgeEquiv_owner
    (edge : (equation588CandidateRawIncidence
      (layerCutExactRegularSequence parameters ell M representative)).Edge) :
    M.data.incidence.lineOfEdge
        (layerCutCandidateRawEdgeEquiv parameters ell M representative edge) =
      layerCutCandidateRawLineEquiv parameters ell M representative
        ((equation588CandidateRawIncidence
          (layerCutExactRegularSequence parameters ell M representative)).lineOfEdge edge) := by
  let candidate := equation588CandidateRawIncidence
    (layerCutExactRegularSequence parameters ell M representative)
  by_cases empty : candidate.edgeForm edge = .emptyEnd
  · rw [layerCutCandidateRawEdgeEquiv_empty parameters ell M representative ⟨edge, empty⟩]
    exact layerCutCandidateEmptyEdgeEquivOriginal_owner
      parameters ell M representative ⟨edge, empty⟩
  · obtain ⟨port, rfl⟩ := (candidate.edge_ne_emptyEnd_iff_exists_port
      (equation588CandidateRawIncidence_linePathWellFormed
        (layerCutExactRegularSequence parameters ell M representative)) edge).mp empty
    rw [← layerCutCandidateRawEdgeEquiv_portEdge]
    exact layerCutCandidate_portOwner parameters ell M representative port

end

end Boltzmann.HardSphere
