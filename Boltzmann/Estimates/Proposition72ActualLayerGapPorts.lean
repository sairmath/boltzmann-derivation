module

public import Boltzmann.Estimates.Proposition72TruncationLineIncidenceRecovery
public import Boltzmann.Molecule.LayerTraversalGapBoundary
public import Boltzmann.Molecule.LayerCutTraversalBoundary
public import Boltzmann.Molecule.LayerCutOriginalBondBoundaries

/-!
# Actual layer-end ports across a genuinely empty physical-layer gap

The existing complete original traversal, consecutive layer-filter theorem
and actual cut boundary naming recover a shared original bond from two
actual cut-end ports. This helper needs no regular-F qualification and no
candidate gluing, original edge-equality or desired isomorphism premise.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData
open Classical
noncomputable section

private theorem decodedPortEdge_of_named (data : MoleculeData) (wellFormed : data.WellFormed)
    (layer : AtomLayer data.layers.bounds)
    (port : (data.layerCutMoleculeData wellFormed layer).incidence.Port)
    (edge : data.LayerIncidentEdge layer)
    (named : (data.layerCutMoleculeData wellFormed layer).incidence.portEdge port =
      data.layerCutEdgeEquivIdentity layer (Sum.inl edge)) :
    data.incidence.portEdge (data.layerCutPortSigmaEquiv wellFormed ⟨layer, port⟩) = edge.1 := by
  let original := (data.layerCutPortEquivIdentity layer).symm port
  have naming := data.layerCutRawIncidence_portEdge_naming wellFormed layer
    (data.layerCutInitialLinkCount layer) original
  rw [Equiv.apply_symm_apply] at naming
  have equal : data.layerPortCutEdge layer original = Sum.inl edge :=
    (data.layerCutEdgeEquivIdentity layer).injective (naming.symm.trans named)
  exact (data.layerPortCutEdge_eq_inl_iff layer original edge).mp equal

/-- An actual bond with an omitted opposite endpoint becomes an actual
cut end on its retained port's side. All original edge identities remain. -/
theorem layerCutPort_crossingEnd (data : MoleculeData) (wellFormed : data.WellFormed)
    (layer : AtomLayer data.layers.bounds)
    (port : (data.layerCutMoleculeData wellFormed layer).incidence.Port)
    (other : data.incidence.Port)
    (same : data.incidence.portEdge (data.layerCutPortSigmaEquiv wellFormed ⟨layer, port⟩) =
      data.incidence.portEdge other)
    (bond : data.incidence.edgeForm
      (data.incidence.portEdge (data.layerCutPortSigmaEquiv wellFormed ⟨layer, port⟩)) = .bond)
    (omitted : data.layers.atomLayer (data.incidence.portAtom other) ≠ layer) :
    (data.layerCutMoleculeData wellFormed layer).incidence.IsEndOnSide
      (data.incidence.portSide (data.layerCutPortSigmaEquiv wellFormed ⟨layer, port⟩))
      ((data.layerCutMoleculeData wellFormed layer).incidence.portEdge port) := by
  let original := (data.layerCutPortEquivIdentity layer).symm port
  have kept : data.incidence.portAtom original.1 ∈ data.layers.atomsAt layer :=
    (data.layers.mem_atomsAt layer _).mpr original.2
  let retained : data.LayerIncidentEdge layer :=
    ⟨data.incidence.portEdge original.1, original.1, rfl, kept⟩
  have crossing : BondCrossesAtomSubmolecule data (data.layers.atomsAt layer) retained.1 :=
    ⟨bond, ⟨original.1, (data.incidence.mem_portsOfEdge _ _).mpr rfl, kept⟩,
      ⟨other, (data.incidence.mem_portsOfEdge _ _).mpr same.symm,
        fun member => omitted ((data.layers.mem_atomsAt layer _).mp member)⟩⟩
  have naming := data.layerCutRawIncidence_portEdge_naming wellFormed layer
    (data.layerCutInitialLinkCount layer) original
  rw [Equiv.apply_symm_apply] at naming
  change (data.layerCutMoleculeData wellFormed layer).incidence.portEdge port =
    data.layerCutEdgeEquivIdentity layer (Sum.inl retained) at naming
  rw [naming]
  exact data.layerCutCrossingBond_isEndOnSide wellFormed layer (data.layerCutInitialLinkCount layer)
    retained crossing ⟨data.incidence.portAtom original.1, kept⟩ (data.incidence.portSide original.1)
    ((data.incidence.edgeAtAtomOnSide_iff _ _ _).mpr ⟨original.1, rfl, rfl, rfl⟩)

/-- Actual top/bottom cut ports on the same original line, with no original
line atom in the strict physical-layer gap, recover ONE actual original
bond. End status and both original ports are retained pointwise. -/
theorem layerCutGapPorts_sharedOriginalBond (data : MoleculeData) (wellFormed : data.WellFormed)
    (lower upper : AtomLayer data.layers.bounds) (ordered : lower.1 < upper.1)
    (lowerPort : (data.layerCutMoleculeData wellFormed lower).incidence.Port)
    (upperPort : (data.layerCutMoleculeData wellFormed upper).incidence.Port)
    (lowerTop : (data.layerCutMoleculeData wellFormed lower).incidence.IsTopEnd
      ((data.layerCutMoleculeData wellFormed lower).incidence.portEdge lowerPort))
    (upperBottom : (data.layerCutMoleculeData wellFormed upper).incidence.IsBottomEnd
      ((data.layerCutMoleculeData wellFormed upper).incidence.portEdge upperPort))
    (line : data.incidence.Line)
    (lowerOwner : data.incidence.lineOfEdge
      (data.incidence.portEdge (data.layerCutPortSigmaEquiv wellFormed ⟨lower, lowerPort⟩)) = line)
    (upperOwner : data.incidence.lineOfEdge
      (data.incidence.portEdge (data.layerCutPortSigmaEquiv wellFormed ⟨upper, upperPort⟩)) = line)
    (gap : ∀ atom : data.incidence.Atom, data.incidence.AtomOnLine atom line →
      ¬ (lower.1 < (data.layers.atomLayer atom).1 ∧ (data.layers.atomLayer atom).1 < upper.1)) :
    ∃ edge : data.incidence.Edge, data.incidence.edgeForm edge = .bond ∧
      data.incidence.portEdge (data.layerCutPortSigmaEquiv wellFormed ⟨lower, lowerPort⟩) = edge ∧
      data.incidence.portEdge (data.layerCutPortSigmaEquiv wellFormed ⟨upper, upperPort⟩) = edge := by
  let lowerOriginal := (data.layerCutPortEquivIdentity lower).symm lowerPort
  let upperOriginal := (data.layerCutPortEquivIdentity upper).symm upperPort
  have lowerOn : data.incidence.AtomOnLine (data.incidence.portAtom lowerOriginal.1) line :=
    ⟨lowerOriginal.1, rfl, lowerOwner⟩
  have upperOn : data.incidence.AtomOnLine (data.incidence.portAtom upperOriginal.1) line :=
    ⟨upperOriginal.1, rfl, upperOwner⟩
  have lowerOccurs : data.layers.LineOccursAt line lower := by
    rw [← lowerOriginal.2]
    exact wellFormed.atomsWithinLifespans lowerOn
  have upperOccurs : data.layers.LineOccursAt line upper := by
    rw [← upperOriginal.2]
    exact wellFormed.atomsWithinLifespans upperOn
  let lowerLine : data.ExactLayerLine lower :=
    ⟨line, (data.layers.mem_linesOccurringAt lower line).mpr lowerOccurs⟩
  let upperLine : data.ExactLayerLine upper :=
    ⟨line, (data.layers.mem_linesOccurringAt upper line).mpr upperOccurs⟩
  have lowerNamed : (data.layerCutMoleculeData wellFormed lower).incidence.lineOfEdge
      ((data.layerCutMoleculeData wellFormed lower).incidence.portEdge lowerPort) =
      data.layerCutLineEquivIdentity lower lowerLine := by
    apply (data.layerCutLineEquivIdentity lower).symm.injective
    apply Subtype.ext
    rw [Equiv.symm_apply_apply]
    exact (data.layerCutPortSigmaEquiv_owner wellFormed lower lowerPort).trans lowerOwner
  have upperNamed : (data.layerCutMoleculeData wellFormed upper).incidence.lineOfEdge
      ((data.layerCutMoleculeData wellFormed upper).incidence.portEdge upperPort) =
      data.layerCutLineEquivIdentity upper upperLine := by
    apply (data.layerCutLineEquivIdentity upper).symm.injective
    apply Subtype.ext
    rw [Equiv.symm_apply_apply]
    exact (data.layerCutPortSigmaEquiv_owner wellFormed upper upperPort).trans upperOwner
  obtain ⟨start, whole, edgeNodup, atomNodup, wholeEdges, lowerNonempty⟩ :=
    data.exists_traversal_of_layer_intersects wellFormed lower line
      ⟨data.incidence.portAtom lowerOriginal.1,
        (data.layers.mem_atomsAt lower _).mpr lowerOriginal.2, lowerOn⟩
  have upperNonempty : whole.atoms.filter (fun atom => decide (data.layers.atomLayer atom = upper)) ≠ [] := by
    have member : data.incidence.portAtom upperOriginal.1 ∈ whole.atoms := List.mem_toFinset.mp
      (data.incidence.atomsOnLine_subset_traversal_atoms wellFormed.linePathWellFormed line whole wholeEdges
        ((data.incidence.mem_atomsOnLine line _).mpr upperOn))
    have kept : data.incidence.portAtom upperOriginal.1 ∈
        whole.atoms.filter (fun atom => decide (data.layers.atomLayer atom = upper)) :=
      List.mem_filter.mpr ⟨member, decide_eq_true upperOriginal.2⟩
    intro empty
    rw [empty] at kept
    exact List.not_mem_nil kept
  have gapEmpty : ∀ atom ∈ whole.atoms,
      ¬ (lower.1 < (data.layers.atomLayer atom).1 ∧ (data.layers.atomLayer atom).1 < upper.1) := by
    intro atom member
    exact gap atom (whole.atomOnLine_of_mem_atoms
      (wellFormed.lineEndWellFormed.lineOfEdge_bottomEndOf line) member)
  obtain ⟨before, after, lowerEdge, bridge, upperEdge, lowerStart, upperStart,
      lowerWalk, upperWalk, _, lowerAtoms, upperAtoms, lowerEdges, upperEdges, parentVia, _, _⟩ :=
    whole.exists_layerGapSubtraversals data.layers wellFormed.parentLayersMonotone lower upper ordered
      lowerNonempty upperNonempty gapEmpty
  have lowerEdgeMember : lowerEdge ∈ whole.edges := by
    apply List.mem_of_mem_drop
    apply List.mem_of_mem_take
    rw [← lowerEdges]
    exact lowerWalk.incoming_mem_edges
  have lowerEdgeOwner : data.incidence.lineOfEdge lowerEdge = line :=
    whole.lineOfEdge_eq_of_mem_edges (wellFormed.lineEndWellFormed.lineOfEdge_bottomEndOf line) lowerEdgeMember
  have bridgeOwner : data.incidence.lineOfEdge bridge = line :=
    lowerWalk.lineOfEdge_eq_of_mem_edges lowerEdgeOwner lowerWalk.top_mem_edges
  have lowerEdgeNodup : lowerWalk.edges.Nodup := by rw [lowerEdges]; exact edgeNodup.drop.take
  have upperEdgeNodup : upperWalk.edges.Nodup := by rw [upperEdges]; exact edgeNodup.drop.take
  have lowerAtomNodup : lowerWalk.atoms.Nodup := by rw [lowerAtoms]; exact atomNodup.filter _
  have upperAtomNodup : upperWalk.atoms.Nodup := by rw [upperAtoms]; exact atomNodup.filter _
  obtain ⟨_, lowerBridge, _, lowerValue, _, lowerBoundary⟩ :=
    data.layerCutMoleculeTraversalBoundary_of_fullTraversal wellFormed lower lowerLine
      whole wholeEdges lowerWalk lowerAtoms lowerEdgeNodup lowerAtomNodup lowerEdgeOwner
  obtain ⟨upperBridge, _, upperValue, _, upperBoundary, _⟩ :=
    data.layerCutMoleculeTraversalBoundary_of_fullTraversal wellFormed upper upperLine
      whole wholeEdges upperWalk upperAtoms upperEdgeNodup upperAtomNodup bridgeOwner
  let lowerEnds := (data.layerCutMoleculeData_wellFormed wellFormed lower).lineEndWellFormed
  let upperEnds := (data.layerCutMoleculeData_wellFormed wellFormed upper).lineEndWellFormed
  have lowerSelected : (data.layerCutMoleculeData wellFormed lower).incidence.portEdge lowerPort =
      (lowerEnds.topEndOf (data.layerCutLineEquivIdentity lower lowerLine)).1 :=
    (lowerEnds.existsUnique_topEnd _).unique ⟨lowerTop, lowerNamed⟩
      ⟨(lowerEnds.topEndOf _).2, lowerEnds.lineOfEdge_topEndOf _⟩
  have upperSelected : (data.layerCutMoleculeData wellFormed upper).incidence.portEdge upperPort =
      (upperEnds.bottomEndOf (data.layerCutLineEquivIdentity upper upperLine)).1 :=
    (upperEnds.existsUnique_bottomEnd _).unique ⟨upperBottom, upperNamed⟩
      ⟨(upperEnds.bottomEndOf _).2, upperEnds.lineOfEdge_bottomEndOf _⟩
  exact ⟨bridge, parentVia.1,
    (decodedPortEdge_of_named data wellFormed lower lowerPort lowerBridge
      (lowerSelected.trans lowerBoundary)).trans lowerValue,
    (decodedPortEdge_of_named data wellFormed upper upperPort upperBridge
      (upperSelected.trans upperBoundary)).trans upperValue⟩

end
end Boltzmann.Molecule.MoleculeData
