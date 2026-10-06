module

public import Boltzmann.HardSphere.LayerCutCompressionSourceBlocks
public import Boltzmann.Molecule.LayerCutTraversalBoundary
public import Boltzmann.HardSphere.LayerCutTaggedAtomPorts
public import Boltzmann.HardSphere.Equation588GlobalEdgeSlotCarrier

/-!
# Actual compression boundary ports recover one original bond

The actual run supplies two full original layer subwalks with a shared
parent edge. Their exact cut endpoint selectors therefore name that same
edge. Decoding each selected actual port through the complete fixed port
and edge naming maps recovers literal original edge identity, not merely
equality of owners. Its bond form comes from the original ParentVia witness.

Source: Definitions 3.1 and 3.18, printed pages 25--27 and 31--32, and
the maximal-empty-run merge preceding (5.88), pages 57--58. No boundary
name, original bridge, full edge recovery or reassembly certificate is
assumed. The two retained endpoints remain distinct actual source ports.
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

private theorem originalPortEdge_of_named_retainedEdge
    (k : PositiveCumulantLayerIndex ell.1)
    (port : ((layerCutExactRegularSequence parameters ell M representative).pieces k).1.data.incidence.Port)
    (edge : M.data.LayerIncidentEdge
      (layerCutSourcePhysicalLayer parameters ell M representative k))
    (named : ((layerCutExactRegularSequence parameters ell M representative).pieces k).1.data.incidence.portEdge
      port = M.data.layerCutEdgeEquivIdentity
        (layerCutSourcePhysicalLayer parameters ell M representative k) (Sum.inl edge)) :
    M.data.incidence.portEdge
      (layerCutTaggedPortEquiv parameters ell M representative ⟨k, port⟩) = edge.1 := by
  let layer := layerCutSourcePhysicalLayer parameters ell M representative k
  let original := (M.data.layerCutPortEquivIdentity layer).symm port
  have naming := M.data.layerCutRawIncidence_portEdge_naming M.wellFormed layer
    (M.data.layerCutInitialLinkCount layer) original
  rw [Equiv.apply_symm_apply] at naming
  have edgeEq : M.data.layerPortCutEdge layer original = Sum.inl edge :=
    (M.data.layerCutEdgeEquivIdentity layer).injective (naming.symm.trans named)
  exact (M.data.layerPortCutEdge_eq_inl_iff layer original edge).mp edgeEq

/-- Both actual role ports of a compression run decode to the SAME
original bond edge; all source boundary and bond evidence is constructed. -/
theorem layerCutCompression_exists_sharedOriginalBond
    (owner : Equation588PushoutLine
      (layerCutExactRegularSequence parameters ell M representative))
    (run : Equation588MaximalEmptyRunCompression
      (layerCutExactRegularSequence parameters ell M representative) owner) :
    ∃ bridge : M.data.incidence.Edge,
      M.data.incidence.edgeForm bridge = .bond ∧
      ∀ role : Equation588MatchedEndRoleTag,
        M.data.incidence.portEdge
          (layerCutTaggedPortEquiv parameters ell M representative
            (equation588MaximalEmptyRunCompressionPortByRole run role)) = bridge := by
  let line := layerCutPushoutLineEquivOriginalLine parameters ell M representative owner
  let lowerLayer := layerCutSourcePhysicalLayer parameters ell M representative run.lower.1.1
  let upperLayer := layerCutSourcePhysicalLayer parameters ell M representative run.upper.1.1
  let lowerDecoded := (M.data.layerCutLineEquivIdentity lowerLayer).symm run.lower.1.2
  let upperDecoded := (M.data.layerCutLineEquivIdentity upperLayer).symm run.upper.1.2
  have lowerOwner : lowerDecoded.1 = line :=
    layerCutOwnerOccurrenceEquiv_rawLine parameters ell M representative owner run.lower
  have upperOwner : upperDecoded.1 = line :=
    layerCutOwnerOccurrenceEquiv_rawLine parameters ell M representative owner run.upper
  let lowerLine : M.data.ExactLayerLine lowerLayer := ⟨line, by
    rw [← lowerOwner]
    exact lowerDecoded.2⟩
  let upperLine : M.data.ExactLayerLine upperLayer := ⟨line, by
    rw [← upperOwner]
    exact upperDecoded.2⟩
  have lowerName : M.data.layerCutLineEquivIdentity lowerLayer lowerLine = run.lower.1.2 := by
    calc
      _ = M.data.layerCutLineEquivIdentity lowerLayer lowerDecoded :=
        congrArg _ (Subtype.ext lowerOwner.symm)
      _ = _ := (M.data.layerCutLineEquivIdentity lowerLayer).apply_symm_apply _
  have upperName : M.data.layerCutLineEquivIdentity upperLayer upperLine = run.upper.1.2 := by
    calc
      _ = M.data.layerCutLineEquivIdentity upperLayer upperDecoded :=
        congrArg _ (Subtype.ext upperOwner.symm)
      _ = _ := (M.data.layerCutLineEquivIdentity upperLayer).apply_symm_apply _
  obtain ⟨wholeStart, whole, before, after, lowerEdge, bridge, upperEdge, lowerStart, upperStart,
      lowerWalk, upperWalk, _, _, wholeEdges, _, lowerAtoms, upperAtoms, _, _,
      lowerEdgeNodup, lowerAtomNodup, upperEdgeNodup, upperAtomNodup,
      lowerEdgeOwner, bridgeOwner, bridgeParent⟩ :=
    layerCutCompression_exists_sourceBlocks parameters ell M representative owner run
  obtain ⟨_, lowerBridge, _, lowerBridgeEq, _, lowerTopName⟩ :=
    M.data.layerCutMoleculeTraversalBoundary_of_fullTraversal M.wellFormed
      lowerLayer lowerLine whole wholeEdges lowerWalk lowerAtoms
      lowerEdgeNodup lowerAtomNodup lowerEdgeOwner
  obtain ⟨upperBridge, _, upperBridgeEq, _, upperBottomName, _⟩ :=
    M.data.layerCutMoleculeTraversalBoundary_of_fullTraversal M.wellFormed
      upperLayer upperLine whole wholeEdges upperWalk upperAtoms
      upperEdgeNodup upperAtomNodup bridgeOwner
  have lowerPortEdge :
      ((layerCutExactRegularSequence parameters ell M representative).pieces run.lower.1.1).1.data.incidence.portEdge
        (equation588MaximalEmptyRunCompressionLowerPort run) =
      M.data.layerCutEdgeEquivIdentity lowerLayer (Sum.inl lowerBridge) := by
    have selected := (((layerCutExactRegularSequence parameters ell M representative).pieces
      run.lower.1.1).1.data.incidence.mem_portsOfEdge _ _).mp
        (equation588MaximalEmptyRunCompressionLowerPort_spec run).1
    calc
      _ = ((M.data.layerCutMoleculeData_wellFormed M.wellFormed lowerLayer).lineEndWellFormed.topEndOf
          run.lower.1.2).1 := selected
      _ = _ := by simpa only [lowerName] using lowerTopName
  have upperPortEdge :
      ((layerCutExactRegularSequence parameters ell M representative).pieces run.upper.1.1).1.data.incidence.portEdge
        (equation588MaximalEmptyRunCompressionUpperPort run) =
      M.data.layerCutEdgeEquivIdentity upperLayer (Sum.inl upperBridge) := by
    have selected := (((layerCutExactRegularSequence parameters ell M representative).pieces
      run.upper.1.1).1.data.incidence.mem_portsOfEdge _ _).mp
        (equation588MaximalEmptyRunCompressionUpperPort_spec run).1
    calc
      _ = ((M.data.layerCutMoleculeData_wellFormed M.wellFormed upperLayer).lineEndWellFormed.bottomEndOf
          run.upper.1.2).1 := selected
      _ = _ := by simpa only [upperName] using upperBottomName
  refine ⟨bridge, bridgeParent.1, ?_⟩
  intro role
  cases role with
  | leftTop =>
      exact (originalPortEdge_of_named_retainedEdge parameters ell M representative run.lower.1.1
        (equation588MaximalEmptyRunCompressionLowerPort run) lowerBridge lowerPortEdge).trans lowerBridgeEq
  | rightBottom =>
      exact (originalPortEdge_of_named_retainedEdge parameters ell M representative run.upper.1.1
        (equation588MaximalEmptyRunCompressionUpperPort run) upperBridge upperPortEdge).trans upperBridgeEq

/-- The two literal recovered port edges are equal, not just their owners. -/
theorem layerCutCompression_originalPortEdges_eq
    (owner : Equation588PushoutLine
      (layerCutExactRegularSequence parameters ell M representative))
    (run : Equation588MaximalEmptyRunCompression
      (layerCutExactRegularSequence parameters ell M representative) owner) :
    M.data.incidence.portEdge (layerCutTaggedPortEquiv parameters ell M representative
      (equation588MaximalEmptyRunCompressionPortByRole run .leftTop)) =
    M.data.incidence.portEdge (layerCutTaggedPortEquiv parameters ell M representative
      (equation588MaximalEmptyRunCompressionPortByRole run .rightBottom)) := by
  obtain ⟨_, _, ports⟩ := layerCutCompression_exists_sharedOriginalBond
    parameters ell M representative owner run
  exact (ports .leftTop).trans (ports .rightBottom).symm

/-- The full global compression-bond representation has the same original
bond at both actual boundary ports, through its literal local-run bridge. -/
theorem layerCutGlobalCompression_exists_sharedOriginalBond
    (bond : Equation588GlobalCompressionBond
      (layerCutExactRegularSequence parameters ell M representative)) :
    ∃ bridge : M.data.incidence.Edge,
      M.data.incidence.edgeForm bridge = .bond ∧
      ∀ role : Equation588MatchedEndRoleTag,
        M.data.incidence.portEdge
          (layerCutTaggedPortEquiv parameters ell M representative
            (equation588GlobalCompressionBoundaryPort (bond, role))) = bridge :=
  layerCutCompression_exists_sharedOriginalBond parameters ell M representative bond.1
    (equation588GlobalCompressionBondRun bond)

end

end Boltzmann.HardSphere
