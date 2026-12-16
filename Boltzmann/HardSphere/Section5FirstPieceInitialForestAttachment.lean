module

public import Boltzmann.HardSphere.Equation588InitialForestRealizationCharacterization
public import Boltzmann.HardSphere.ExactDefinition57Definition320ErrorFBaseBridge

/-!
# Attaching the literal initial forest to an actual first-layer piece

The native first-layer marked term starts with no initial links.  The
literal forest summand supplies exactly those missing links, on its original
previous labels.  This construction changes only the link carrier and its
endpoint map.  It keeps every atom, edge, port, particle line, label and
lifespan.  It does not identify the old and new complete molecule classes:
their link carriers generally have different cardinalities.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5FirstPieceInitialForestAttachment

open Classical Boltzmann.Molecule Boltzmann.Combinatorics
noncomputable section

variable (M : Definition57OneLayerMolecule 1) {H0 : Finset ℕ}
  (forest : Equation571InitialForestSummand H0)
  (included : H0 ⊆ M.molecule.labels.labelSet)

private def raw : RawIncidence :=
  { M.molecule.data.incidence with linkCount := forest.pairs.card }

private def layers : LayerData (raw M forest) where
  bounds := M.molecule.data.layers.bounds
  atomLayer := M.molecule.data.layers.atomLayer
  startLayer := M.molecule.data.layers.startLayer
  finishLayer := M.molecule.data.layers.finishLayer

private def vertexLine (vertex : Equation571InitialVertex H0) :
    M.molecule.data.incidence.Line :=
  Classical.choose ((M.molecule.labels.mem_labelSet vertex.1).mp (included vertex.2))

private theorem vertexLine_label (vertex : Equation571InitialVertex H0) :
    M.molecule.labels (vertexLine M included vertex) = vertex.1 :=
  Classical.choose_spec ((M.molecule.labels.mem_labelSet vertex.1).mp (included vertex.2))

private theorem vertexLine_injective : Function.Injective (vertexLine M included) := by
  intro first second equal
  apply Subtype.ext
  exact (vertexLine_label M included first).symm.trans
    ((congrArg M.molecule.labels equal).trans (vertexLine_label M included second))

private def edgeEquiv : (raw M forest).Link ≃ forest.Edge :=
  Identity.equivFin.trans (Fintype.equivFinOfCardEq (Fintype.card_coe forest.pairs)).symm

private def vertexBottom (vertex : Equation571InitialVertex H0) : (raw M forest).BottomEnd :=
  M.molecule.wellFormed.lineEndWellFormed.bottomEndOf (vertexLine M included vertex)

private theorem vertexBottom_injective : Function.Injective (vertexBottom M forest included) := by
  intro first second equal
  apply vertexLine_injective M included
  have owners := congrArg (fun endEdge : (raw M forest).BottomEnd =>
    (raw M forest).lineOfEdge endEdge.1) equal
  exact (M.molecule.wellFormed.lineEndWellFormed.lineOfEdge_bottomEndOf _).symm.trans
    (owners.trans (M.molecule.wellFormed.lineEndWellFormed.lineOfEdge_bottomEndOf _))

private def links : InitialLinkData (raw M forest) where
  linkEnds link := Sym2.map (vertexBottom M forest included) (edgeEquiv M forest link).1

private def data : MoleculeData where
  incidence := raw M forest
  layers := layers M forest
  links := links M forest included

private def walk {incoming top : M.molecule.data.incidence.Edge}
    {atom : M.molecule.data.incidence.Atom}
    (old : M.molecule.data.incidence.LineTraversal incoming atom top) :
    (raw M forest).LineTraversal incoming atom top :=
  match old with
  | .finish serial => .finish serial
  | .step serial parent rest => .step serial parent (walk rest)

private theorem walk_edges {incoming top : M.molecule.data.incidence.Edge}
    {atom : M.molecule.data.incidence.Atom}
    (old : M.molecule.data.incidence.LineTraversal incoming atom top) :
    (walk M forest old).edges = old.edges := by
  induction old with
  | finish => rfl
  | step _ _ _ ih => exact congrArg (_ :: ·) ih

private theorem walk_atoms {incoming top : M.molecule.data.incidence.Edge}
    {atom : M.molecule.data.incidence.Atom}
    (old : M.molecule.data.incidence.LineTraversal incoming atom top) :
    (walk M forest old).atoms = old.atoms := by
  induction old with
  | finish => rfl
  | step _ _ _ ih => exact congrArg (_ :: ·) ih

private theorem wellFormed : (data M forest included).WellFormed := by
  let old := M.molecule.wellFormed
  let ends : (raw M forest).LineEndWellFormed :=
    ⟨old.lineEndWellFormed.bottomEnd_card, old.lineEndWellFormed.topEnd_card⟩
  have paths : ∀ line, (raw M forest).FormsOrientedLinePath ends line := by
    intro line
    rcases old.formsOrientedLinePath line with empty | nonempty
    · exact Or.inl empty
    · obtain ⟨bottom, top, atom, path, edges, atoms, complete⟩ := nonempty
      refine Or.inr ⟨bottom, top, atom, walk M forest path, ?_, ?_, ?_⟩
      · exact (congrArg List.Nodup (walk_edges M forest path)).mpr edges
      · exact (congrArg List.Nodup (walk_atoms M forest path)).mpr atoms
      · exact (congrArg List.toFinset (walk_edges M forest path)).trans complete
  refine {
    linePathWellFormed := {
      bondOrientation := ⟨old.bondOrientation.bottomPort_card, old.bondOrientation.topPort_card⟩
      nonemptyEndArity := old.nonemptyEndsHaveOnePort
      emptyEndArity := old.emptyEndsHaveNoPorts
      lineEnds := ends
      formsPath := paths }
    atomsHaveTwoTopPorts := old.atomsHaveTwoTopPorts
    atomsHaveTwoBottomPorts := old.atomsHaveTwoBottomPorts
    parentAcyclic := old.parentAcyclic
    layerWellFormed := ⟨old.parentLayersMonotone, old.atomsWithinLifespans⟩
    initialLinkWellFormed := {
      linkEnds_injective := ?_
      ellLo_eq_one := fun _ => M.lowestLayer_eq
      endpoints_start_at_one := ?_ } }
  · intro first second equal
    apply (edgeEquiv M forest).injective
    apply Subtype.ext
    exact Sym2.map.injective (vertexBottom_injective M forest included) equal
  · intro _ endEdge _
    have lower := (M.molecule.data.layers.startLayer
      (M.molecule.data.incidence.lineOfEdge endEdge.1)).lower_le
    have upper := (M.molecule.data.layers.startLayer
      (M.molecule.data.incidence.lineOfEdge endEdge.1)).le_upper
    exact Nat.le_antisymm (upper.trans M.highestLayer_eq.le)
      (M.lowestLayer_eq.symm.le.trans lower)

/-- Add exactly the literal forest links to the original link-free first
piece.  The complete C/O incidence and all original line coordinates remain
definitionally the same.  Empty previous sets and empty forests are allowed. -/
def attached (_noLinks : M.molecule.data.incidence.linkCount = 0) :
    Definition57OneLayerMolecule 1 where
  molecule := {
    data := data M forest included
    wellFormed := wellFormed M forest included
    labels := ⟨M.molecule.labels.toEmbedding⟩ }
  layer_positive := le_rfl
  lowestLayer_eq := M.lowestLayer_eq
  highestLayer_eq := M.highestLayer_eq

variable (noLinks : M.molecule.data.incidence.linkCount = 0)

private theorem linkPair_read (link : (raw M forest).Link) :
    equation571InitialLinkLabelPair (attached M forest included noLinks).molecule link =
      Sym2.map Subtype.val (edgeEquiv M forest link).1 := by
  change Sym2.map M.molecule.labels
    (Sym2.map (fun endEdge : (raw M forest).BottomEnd => (raw M forest).lineOfEdge endEdge.1)
      (Sym2.map (vertexBottom M forest included) (edgeEquiv M forest link).1)) = _
  induction (edgeEquiv M forest link).1 using Sym2.inductionOn with
  | _ first second =>
    change Sym2.mk
      (M.molecule.labels (M.molecule.data.incidence.lineOfEdge
        (M.molecule.wellFormed.lineEndWellFormed.bottomEndOf (vertexLine M included first)).1))
      (M.molecule.labels (M.molecule.data.incidence.lineOfEdge
        (M.molecule.wellFormed.lineEndWellFormed.bottomEndOf (vertexLine M included second)).1)) = _
    rw [M.molecule.wellFormed.lineEndWellFormed.lineOfEdge_bottomEndOf,
      M.molecule.wellFormed.lineEndWellFormed.lineOfEdge_bottomEndOf,
      vertexLine_label, vertexLine_label]
    rfl

/-- Every original forest pair occurs once, with its literal H0 endpoint
labels.  Consequently the existing forest support and bottom-forest readers
apply to this genuinely constructed first piece. -/
theorem attached_realizes :
    forest.Realizes (attached M forest included noLinks).molecule := by
  ext pair
  constructor
  · intro belongs
    obtain ⟨link, _mem, equal⟩ := Finset.mem_image.mp belongs
    exact Finset.mem_image.mpr ⟨(edgeEquiv M forest link).1, (edgeEquiv M forest link).2,
      (linkPair_read M forest included noLinks link).symm.trans equal⟩
  · intro belongs
    obtain ⟨edge, member, equal⟩ := Finset.mem_image.mp belongs
    refine Finset.mem_image.mpr ⟨(edgeEquiv M forest).symm ⟨edge, member⟩,
      Finset.mem_univ _, ?_⟩
    rw [linkPair_read, Equiv.apply_symm_apply]
    exact equal

/-- Attaching the first forest preserves fullness and the literal root set. -/
theorem attached_full_and_roots :
    ((attached M forest included noLinks).molecule.data.IsFull ↔ M.molecule.data.IsFull) ∧
      (attached M forest included noLinks).molecule.labels.rootLabelSet
        (attached M forest included noLinks).molecule.data.layers =
      M.molecule.labels.rootLabelSet M.molecule.data.layers :=
  ⟨Iff.rfl, rfl⟩

private abbrev result := (attached M forest included noLinks).molecule

private theorem skeleton_ends (edge : M.molecule.data.incidence.CSkeletonEdge) :
    ((result M forest included noLinks).data.incidence.orientedCSkeletonEdge
      (result M forest included noLinks).wellFormed.linePathWellFormed edge).firstEdge =
      (M.molecule.data.incidence.orientedCSkeletonEdge M.molecule.wellFormed.linePathWellFormed edge).firstEdge ∧
    ((result M forest included noLinks).data.incidence.orientedCSkeletonEdge
      (result M forest included noLinks).wellFormed.linePathWellFormed edge).lastEdge =
      (M.molecule.data.incidence.orientedCSkeletonEdge M.molecule.wellFormed.linePathWellFormed edge).lastEdge := by
  let next := (result M forest included noLinks).data.incidence.orientedCSkeletonEdge
    (result M forest included noLinks).wellFormed.linePathWellFormed edge
  let original := M.molecule.data.incidence.orientedCSkeletonEdge
    M.molecule.wellFormed.linePathWellFormed edge
  let read : M.molecule.data.incidence.OvSegment :=
    ⟨next.edges, next.nonempty, next.nodup, next.chain⟩
  have equal : read = original :=
    RawIncidence.OvSegment.LinePathWellFormed.ovSegment_eq_of_edges_toFinset_eq
      M.molecule.wellFormed.linePathWellFormed read original
      (((result M forest included noLinks).data.incidence.orientedCSkeletonEdge_toFinset
        (result M forest included noLinks).wellFormed.linePathWellFormed edge).trans
        (M.molecule.data.incidence.orientedCSkeletonEdge_toFinset
          M.molecule.wellFormed.linePathWellFormed edge).symm)
  exact ⟨congrArg RawIncidence.OvSegment.firstEdge equal,
    congrArg RawIncidence.OvSegment.lastEdge equal⟩

private theorem skeleton_form (edge : M.molecule.data.incidence.CSkeletonEdge) :
    (result M forest included noLinks).data.incidence.cSkeletonEdgeForm
      (result M forest included noLinks).wellFormed.linePathWellFormed edge =
    M.molecule.data.incidence.cSkeletonEdgeForm M.molecule.wellFormed.linePathWellFormed edge := by
  have slots : (result M forest included noLinks).data.incidence.cSkeletonEndpointSlotNumber
      (result M forest included noLinks).wellFormed.linePathWellFormed edge =
      M.molecule.data.incidence.cSkeletonEndpointSlotNumber M.molecule.wellFormed.linePathWellFormed edge := by
    let next := (result M forest included noLinks).data.incidence.orientedCSkeletonEdge
      (result M forest included noLinks).wellFormed.linePathWellFormed edge
    let original := M.molecule.data.incidence.orientedCSkeletonEdge M.molecule.wellFormed.linePathWellFormed edge
    have pair : ((next.firstEdge, next.lastEdge) :
        M.molecule.data.incidence.Edge × M.molecule.data.incidence.Edge) =
        (original.firstEdge, original.lastEdge) :=
      Prod.ext (skeleton_ends M forest included noLinks edge).1
        (skeleton_ends M forest included noLinks edge).2
    dsimp only [RawIncidence.cSkeletonEndpointSlotNumber]
    exact congrArg (fun ends : M.molecule.data.incidence.Edge × M.molecule.data.incidence.Edge =>
      (M.molecule.data.incidence.cAtomsAtEdgeSide ends.1 .top).card +
        (M.molecule.data.incidence.cAtomsAtEdgeSide ends.2 .bottom).card) pair
  exact congrArg (fun slots : ℕ => if slots = 2 then RawIncidence.CSkeletonEdgeForm.bond
    else if slots = 1 then .nonemptyEnd else .emptyEnd) slots

private def bondEquiv (cluster : Definition57ExactCluster M.molecule) :
    Definition57ExactClusterBond M.molecule cluster ≃
      Definition57ExactClusterBond (result M forest included noLinks) cluster where
  toFun bond := ⟨⟨bond.1.1, (skeleton_form M forest included noLinks bond.1.1).trans bond.1.2⟩, by
    change (raw M forest).deletedClusterOfEdge _ = _
    rw [(skeleton_ends M forest included noLinks bond.1.1).1]
    exact bond.2⟩
  invFun bond := ⟨⟨bond.1.1, (skeleton_form M forest included noLinks bond.1.1).symm.trans bond.1.2⟩, by
    change M.molecule.data.incidence.deletedClusterOfEdge _ = _
    rw [← (skeleton_ends M forest included noLinks bond.1.1).1]
    exact bond.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def bondGraphIso (cluster : Definition57ExactCluster M.molecule) :
    FiniteUndirectedMultigraphIso (definition57ExactClusterBondMultigraph M.molecule cluster)
      (definition57ExactClusterBondMultigraph (result M forest included noLinks) cluster) where
  vertexEquiv := Equiv.refl _
  edgeEquiv := bondEquiv M forest included noLinks cluster
  endpoints_map := by
    intro bond
    have lower : definition57ExactClusterBondLowerEndpoint (result M forest included noLinks) cluster
        (bondEquiv M forest included noLinks cluster bond) =
        definition57ExactClusterBondLowerEndpoint M.molecule cluster bond := by
      apply Subtype.ext
      apply Subtype.ext
      apply M.molecule.wellFormed.linePathWellFormed.eq_atom_of_edgeAtAtomOnSide
      · have incident := ((result M forest included noLinks).data.incidence.mem_cAtomsAtEdgeSide _ _ _).mp
          (definition57ExactBondLowerCAtom_mem (result M forest included noLinks).wellFormed.linePathWellFormed
            (bondEquiv M forest included noLinks cluster bond).1)
        exact (skeleton_ends M forest included noLinks bond.1.1).1 ▸ incident
      · exact (M.molecule.data.incidence.mem_cAtomsAtEdgeSide _ _ _).mp
          (definition57ExactBondLowerCAtom_mem M.molecule.wellFormed.linePathWellFormed bond.1)
    have upper : definition57ExactClusterBondUpperEndpoint (result M forest included noLinks) cluster
        (bondEquiv M forest included noLinks cluster bond) =
        definition57ExactClusterBondUpperEndpoint M.molecule cluster bond := by
      apply Subtype.ext
      apply Subtype.ext
      apply M.molecule.wellFormed.linePathWellFormed.eq_atom_of_edgeAtAtomOnSide
      · have incident := ((result M forest included noLinks).data.incidence.mem_cAtomsAtEdgeSide _ _ _).mp
          (definition57ExactBondUpperCAtom_mem (result M forest included noLinks).wellFormed.linePathWellFormed
            (bondEquiv M forest included noLinks cluster bond).1)
        exact (skeleton_ends M forest included noLinks bond.1.1).2 ▸ incident
      · exact (M.molecule.data.incidence.mem_cAtomsAtEdgeSide _ _ _).mp
          (definition57ExactBondUpperCAtom_mem M.molecule.wellFormed.linePathWellFormed bond.1)
    change Sym2.mk _ _ = Sym2.map id (Sym2.mk _ _)
    rw [lower, upper]
    rfl

private theorem clusterBounds_iff (caps : Definition57Parameters) :
    Definition57ExactEveryClusterWithinBounds caps (result M forest included noLinks) ↔
      Definition57ExactEveryClusterWithinBounds caps M.molecule := by
  have counts (cluster : Definition57ExactCluster M.molecule) :
      definition57ExactClusterRecollisionNumber (result M forest included noLinks) cluster =
        definition57ExactClusterRecollisionNumber M.molecule cluster :=
    (bondGraphIso M forest included noLinks cluster).circuitRank_eq.symm
  constructor <;> intro bounded cluster
  · exact ⟨(bounded cluster).1, (counts cluster) ▸ (bounded cluster).2⟩
  · exact ⟨(bounded cluster).1, (counts cluster).symm ▸ (bounded cluster).2⟩

private theorem clusterGraph_eq :
    (result M forest included noLinks).data.incidence.deletedClusterGraph
        (result M forest included noLinks).wellFormed.atomsHaveTwoBottomPorts =
      M.molecule.data.incidence.deletedClusterGraph M.molecule.wellFormed.atomsHaveTwoBottomPorts := by
  apply congrArg (fun endpoints : M.molecule.data.incidence.OAtom →
      Sym2 M.molecule.data.incidence.DeletedCluster =>
    ({ endpoints := endpoints } : FiniteUndirectedMultigraph
      M.molecule.data.incidence.DeletedCluster M.molecule.data.incidence.OAtom))
  funext atom
  let old := M.molecule.data.incidence.bottomPortPair M.molecule.wellFormed.atomsHaveTwoBottomPorts atom.1
  let pair : (raw M forest).BottomPortPair atom.1 :=
    ⟨old.first, old.second, old.first_ne_second, old.exact_ports⟩
  exact ((raw M forest).deletedClusterEndpoints_eq_pair
    (result M forest included noLinks).wellFormed.atomsHaveTwoBottomPorts atom pair).trans
      (M.molecule.data.incidence.deletedClusterEndpoints_eq_pair
        M.molecule.wellFormed.atomsHaveTwoBottomPorts atom old).symm

private theorem common_iff (caps : Definition57Parameters) (Q : Finset ℕ) :
    Definition57ExactCommonRepresentativeConditionsAtRoot caps 1 Q (result M forest included noLinks) ↔
      Definition57ExactCommonRepresentativeConditionsAtRoot caps 1 Q M.molecule := by
  unfold Definition57ExactCommonRepresentativeConditionsAtRoot
  rw [clusterBounds_iff]
  change (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧
    ((result M forest included noLinks).data.incidence.deletedClusterGraph
      (result M forest included noLinks).wellFormed.atomsHaveTwoBottomPorts).IsForest) ↔ _
  rw [clusterGraph_eq]
  rfl

/-- Both actual Definition-5.7 source qualifications survive attachment,
including the error family's unique saturated component and all cluster
caps.  No condition is added to the terminal previous-label subset. -/
theorem attached_qualifications (caps : Definition57Parameters) (Q : Finset ℕ) :
    (Definition57ExactIsFRepresentativeAtRoot caps 1 Q (attached M forest included noLinks).molecule ↔
      Definition57ExactIsFRepresentativeAtRoot caps 1 Q M.molecule) ∧
    (Definition57ExactIsFErrorRepresentativeAtRoot caps 1 Q (attached M forest included noLinks).molecule ↔
      Definition57ExactIsFErrorRepresentativeAtRoot caps 1 Q M.molecule) ∧
    (Definition514RootDescendsIntoLabels (attached M forest included noLinks).molecule H0 ↔
      Definition514RootDescendsIntoLabels M.molecule H0) := by
  constructor
  · unfold Definition57ExactIsFRepresentativeAtRoot
    rw [common_iff]
    rfl
  · constructor
    · unfold Definition57ExactIsFErrorRepresentativeAtRoot
      rw [common_iff]
      rfl
    · rfl

end
end Boltzmann.HardSphere.Section5FirstPieceInitialForestAttachment
