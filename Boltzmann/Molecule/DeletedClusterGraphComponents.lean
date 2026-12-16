module

public import Boltzmann.Molecule.DeletedClusterGraph

/-!
# Components of the all-O-deleted auxiliary graph

For a well-formed molecule, the auxiliary multigraph from paper Definition
3.11 reconnects exactly the clusters obtained after deleting every O-atom.
Its connected components are therefore precisely the connected components of
the complete molecule.

The proof does not add local branch-pairing data.  A bottom incidence supplies
a serial branch directly from the certified particle-line traversal.  A top
incidence has a predecessor in that traversal.  Consequently every edge
incident to an O-atom belongs to one of the two branches recorded by the
intrinsic bottom-port endpoint pair.  Loops, parallel O-atom identities, and
isolated clusters represented by empty ends remain literal throughout.
-/

@[expose] public section

namespace Boltzmann.Molecule

open Boltzmann.Combinatorics

namespace RawIncidence

noncomputable section

/-! ## Every atomic incidence belongs to a serial branch -/

/-- Every top-side incidence in a certified particle-line path has a serial
predecessor at the same atom. -/
theorem LinePathWellFormed.exists_serialAt_of_top_incidence
    {M : RawIncidence} (hpath : M.LinePathWellFormed)
    {atom : M.Atom} {edge : M.Edge}
    (htop : M.EdgeAtAtomOnSide atom .top edge) :
    ∃ lower : M.Edge, M.SerialAt atom lower edge := by
  let line := M.lineOfEdge edge
  have hedgeMem : edge ∈ M.edgesOfLine line :=
    (M.mem_edgesOfLine line edge).mpr rfl
  have hbottomNonempty :
      M.edgeForm (hpath.lineEnds.bottomEndOf line).1 ≠ .emptyEnd := by
    intro hempty
    rw [hpath.edgesOfLine_eq_singleton_of_bottom_emptyEnd line hempty]
      at hedgeMem
    have hedgeEq : edge = (hpath.lineEnds.bottomEndOf line).1 := by
      simpa using hedgeMem
    exact hpath.not_edgeAtAtomOnSide_of_emptyEnd hempty atom .top
      (hedgeEq ▸ htop)
  rcases hpath.exists_traversal_of_bottom_not_emptyEnd line hbottomNonempty with
    ⟨_htopNonempty, start, walk, _hnodupEdges, _hnodupAtoms, hedges⟩
  have hedgeWalk : edge ∈ walk.edges := by
    have : edge ∈ walk.edges.toFinset := by
      rw [hedges, M.mem_edgesOfLine]
    simpa using this
  rcases hpath.eq_incoming_or_exists_transition_of_top_incidence walk
      hedgeWalk htop with hedgeBottom | htransition
  · exact False.elim
      (hpath.not_edgeAtAtomOnSide_top_of_bottomEnd
        (hpath.lineEnds.bottomEndOf line).2 hbottomNonempty atom
        (hedgeBottom ▸ htop))
  · rcases htransition with ⟨lower, hlower⟩
    exact ⟨lower, walk.serialAt_of_mem_transitions hlower⟩

/-- Every edge incident to an atom on either side belongs to a serial branch
through that atom. -/
theorem LinePathWellFormed.exists_serialAt_of_incidence
    {M : RawIncidence} (hpath : M.LinePathWellFormed)
    {atom : M.Atom} {side : Side} {edge : M.Edge}
    (hincidence : M.EdgeAtAtomOnSide atom side edge) :
    ∃ lower upper : M.Edge,
      M.SerialAt atom lower upper ∧ (edge = lower ∨ edge = upper) := by
  cases side with
  | bottom =>
      rcases (M.edgeAtAtomOnSide_iff atom .bottom edge).mp hincidence with
        ⟨port, hportAtom, hportSide, hportEdge⟩
      have hport : port ∈ M.bottomPortsAt atom :=
        (M.mem_bottomPortsAt atom port).mpr ⟨hportAtom, hportSide⟩
      rcases hpath.exists_serialAt_portEdge hport with ⟨upper, hserial⟩
      exact ⟨edge, upper, hportEdge.symm ▸ hserial, Or.inl rfl⟩
  | top =>
      rcases hpath.exists_serialAt_of_top_incidence hincidence with
        ⟨lower, hserial⟩
      exact ⟨lower, edge, hserial, Or.inr rfl⟩

/-- The deleted cluster owned by any edge incident to an O-atom occurs in
that O-atom's intrinsic endpoint pair. -/
theorem deletedClusterOfEdge_mem_deletedClusterEndpoints_of_incidence
    (M : RawIncidence) (hpath : M.LinePathWellFormed)
    (hbottom : M.AtomsHaveTwoBottomPorts) (atom : M.OAtom)
    {side : Side} {edge : M.Edge}
    (hincidence : M.EdgeAtAtomOnSide atom.1 side edge) :
    M.deletedClusterOfEdge edge ∈
      M.deletedClusterEndpoints hbottom atom := by
  rcases hpath.exists_serialAt_of_incidence hincidence with
    ⟨lower, upper, hserial, hedge⟩
  apply (M.mem_deletedClusterEndpoints_iff hpath hbottom atom
    (M.deletedClusterOfEdge edge)).mpr
  refine ⟨lower, upper, hserial, ?_⟩
  rcases hedge with rfl | rfl
  · rfl
  · exact M.deletedClusterOfEdge_eq_of_oSerialAt atom hserial

/-! ## Exact recovery of complete-molecule connectivity -/

/-- Any two members of one auxiliary endpoint pair lie in the same graph
component.  If the endpoint pair is a loop this is reflexivity; otherwise the
literal O-atom identity supplies the connecting edge. -/
theorem deletedClusterGraph_sameComponent_of_mem_endpoints
    (M : RawIncidence) (hbottom : M.AtomsHaveTwoBottomPorts)
    (atom : M.OAtom) {first second : M.DeletedCluster}
    (hfirst : first ∈ M.deletedClusterEndpoints hbottom atom)
    (hsecond : second ∈ M.deletedClusterEndpoints hbottom atom) :
    (M.deletedClusterGraph hbottom).SameComponent first second := by
  let pair := M.bottomPortPair hbottom atom.1
  rw [M.deletedClusterEndpoints_eq_pair hbottom atom pair] at hfirst hsecond
  simp only [Sym2.mem_iff] at hfirst hsecond
  rcases hfirst with hfirst | hfirst <;>
    rcases hsecond with hsecond | hsecond
  · rw [hfirst, hsecond]
    exact Relation.EqvGen.refl _
  · rw [hfirst, hsecond]
    apply Relation.EqvGen.rel _ _
    exact ⟨atom, M.deletedClusterEndpoints_eq_pair hbottom atom pair⟩
  · rw [hfirst, hsecond]
    apply Relation.EqvGen.rel _ _
    exact ⟨atom, (M.deletedClusterGraph hbottom).connects_symm
      (M.deletedClusterEndpoints_eq_pair hbottom atom pair)⟩
  · rw [hfirst, hsecond]
    exact Relation.EqvGen.refl _

/-- One complete-molecule edge adjacency is recovered by connectivity in the
all-O-deleted auxiliary graph.  At a C-atom the two edge owners are already
the same deleted cluster; at an O-atom its literal graph edge reconnects the
two serial branches. -/
theorem moleculeEdgeAdjacent_deletedClusterGraph_sameComponent
    (M : RawIncidence) (hpath : M.LinePathWellFormed)
    (hbottom : M.AtomsHaveTwoBottomPorts) {first second : M.Edge}
    (hadjacent : M.MoleculeEdgeAdjacent first second) :
    (M.deletedClusterGraph hbottom).SameComponent
      (M.deletedClusterOfEdge first) (M.deletedClusterOfEdge second) := by
  rcases hadjacent with
    ⟨atom, firstSide, secondSide, hfirstIncidence, hsecondIncidence⟩
  cases hatom : M.atomKind atom with
  | C =>
      have hclusters : M.deletedClusterOfEdge first =
          M.deletedClusterOfEdge second :=
        (M.deletedClusterOfEdge_eq_iff first second).mpr
          (Relation.EqvGen.rel _ _ (Or.inl
            ⟨atom, firstSide, secondSide, hatom,
              hfirstIncidence, hsecondIncidence⟩))
      rw [hclusters]
      exact Relation.EqvGen.refl _
  | O =>
      let oAtom : M.OAtom := ⟨atom, hatom⟩
      exact M.deletedClusterGraph_sameComponent_of_mem_endpoints hbottom oAtom
        (M.deletedClusterOfEdge_mem_deletedClusterEndpoints_of_incidence
          hpath hbottom oAtom hfirstIncidence)
        (M.deletedClusterOfEdge_mem_deletedClusterEndpoints_of_incidence
          hpath hbottom oAtom hsecondIncidence)

/-- Complete-molecule connectivity maps to graph connectivity between the
corresponding deleted-cluster owners. -/
theorem sameComponent_deletedClusterGraph_of_sameMoleculeComponent
    (M : RawIncidence) (hpath : M.LinePathWellFormed)
    (hbottom : M.AtomsHaveTwoBottomPorts) {first second : M.Edge}
    (hsame : M.SameMoleculeComponent first second) :
    (M.deletedClusterGraph hbottom).SameComponent
      (M.deletedClusterOfEdge first) (M.deletedClusterOfEdge second) := by
  induction hsame with
  | rel first second hadjacent =>
      exact M.moleculeEdgeAdjacent_deletedClusterGraph_sameComponent
        hpath hbottom hadjacent
  | refl edge => exact Relation.EqvGen.refl _
  | symm first second _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans first second third _ _ ihFirst ihSecond =>
      exact Relation.EqvGen.trans _ _ _ ihFirst ihSecond

/-- One auxiliary graph adjacency preserves the containing complete molecule
component. -/
theorem deletedClusterGraph_adjacent_moleculeComponent_eq
    (M : RawIncidence) (hpath : M.LinePathWellFormed)
    (hbottom : M.AtomsHaveTwoBottomPorts) {first second : M.DeletedCluster}
    (hadjacent : (M.deletedClusterGraph hbottom).Adjacent first second) :
    M.deletedClusterToMoleculeComponent first =
      M.deletedClusterToMoleculeComponent second := by
  rcases hadjacent with ⟨atom, hconnects⟩
  rcases (M.deletedClusterGraph_connects_iff hpath hbottom atom first second).mp
      hconnects with
    ⟨firstLower, firstUpper, secondLower, secondUpper,
      hfirstSerial, hsecondSerial, _hlines, hfirstOwner, hsecondOwner⟩
  rw [← hfirstOwner, ← hsecondOwner]
  simp only [M.deletedClusterToMoleculeComponent_deletedClusterOfEdge]
  apply (M.moleculeComponentOfEdge_eq_iff firstLower secondLower).mpr
  exact Relation.EqvGen.rel _ _
    ⟨atom.1, .bottom, .bottom, hfirstSerial.1, hsecondSerial.1⟩

/-- Auxiliary graph connectivity preserves the containing complete molecule
component. -/
theorem deletedClusterGraph_sameComponent_moleculeComponent_eq
    (M : RawIncidence) (hpath : M.LinePathWellFormed)
    (hbottom : M.AtomsHaveTwoBottomPorts) {first second : M.DeletedCluster}
    (hsame : (M.deletedClusterGraph hbottom).SameComponent first second) :
    M.deletedClusterToMoleculeComponent first =
      M.deletedClusterToMoleculeComponent second := by
  induction hsame with
  | rel first second hadjacent =>
      exact M.deletedClusterGraph_adjacent_moleculeComponent_eq
        hpath hbottom hadjacent
  | refl cluster => rfl
  | symm first second _ ih => exact ih.symm
  | trans first second third _ _ ihFirst ihSecond =>
      exact ihFirst.trans ihSecond

/-- Source-exact connectivity theorem: two all-O-deleted clusters lie in the
same auxiliary graph component exactly when they lie in the same complete
molecule component. -/
theorem deletedClusterGraph_sameComponent_iff_moleculeComponent_eq
    (M : RawIncidence) (hpath : M.LinePathWellFormed)
    (hbottom : M.AtomsHaveTwoBottomPorts) (first second : M.DeletedCluster) :
    (M.deletedClusterGraph hbottom).SameComponent first second ↔
      M.deletedClusterToMoleculeComponent first =
        M.deletedClusterToMoleculeComponent second := by
  constructor
  · exact M.deletedClusterGraph_sameComponent_moleculeComponent_eq
      hpath hbottom
  · intro hcomponents
    refine Quotient.inductionOn first ?_ hcomponents
    intro firstEdge hcomponents
    refine Quotient.inductionOn second ?_ hcomponents
    intro secondEdge hcomponents
    apply M.sameComponent_deletedClusterGraph_of_sameMoleculeComponent
      hpath hbottom
    apply (M.moleculeComponentOfEdge_eq_iff firstEdge secondEdge).mp
    change M.moleculeComponentOfEdge firstEdge =
      M.moleculeComponentOfEdge secondEdge at hcomponents
    exact hcomponents

/-! ## Canonical component equivalence -/

/-- A graph component maps to the complete molecule component containing any
of its deleted-cluster vertices. -/
def deletedClusterGraphComponentToMoleculeComponent
    (M : RawIncidence) (hpath : M.LinePathWellFormed)
    (hbottom : M.AtomsHaveTwoBottomPorts) :
    (M.deletedClusterGraph hbottom).Component → M.MoleculeComponent :=
  Quotient.lift M.deletedClusterToMoleculeComponent fun _ _ hsame =>
    M.deletedClusterGraph_sameComponent_moleculeComponent_eq
      hpath hbottom hsame

/-- A complete molecule component maps to the auxiliary graph component of
the deleted cluster owned by any representative edge. -/
def moleculeComponentToDeletedClusterGraphComponent
    (M : RawIncidence) (hpath : M.LinePathWellFormed)
    (hbottom : M.AtomsHaveTwoBottomPorts) :
    M.MoleculeComponent → (M.deletedClusterGraph hbottom).Component :=
  Quotient.lift
    (fun edge => (M.deletedClusterGraph hbottom).componentOf
      (M.deletedClusterOfEdge edge))
    fun _ _ hsame =>
      ((M.deletedClusterGraph hbottom).componentOf_eq_iff _ _).mpr
        (M.sameComponent_deletedClusterGraph_of_sameMoleculeComponent
          hpath hbottom hsame)

/-- Connected components of the exact all-O-deleted auxiliary graph are
canonically equivalent to complete molecule components. -/
def deletedClusterGraphComponentEquivMoleculeComponent
    (M : RawIncidence) (hpath : M.LinePathWellFormed)
    (hbottom : M.AtomsHaveTwoBottomPorts) :
    (M.deletedClusterGraph hbottom).Component ≃ M.MoleculeComponent where
  toFun := M.deletedClusterGraphComponentToMoleculeComponent hpath hbottom
  invFun := M.moleculeComponentToDeletedClusterGraphComponent hpath hbottom
  left_inv component := by
    refine Quotient.inductionOn component ?_
    intro cluster
    refine Quotient.inductionOn cluster ?_
    intro edge
    rfl
  right_inv component := by
    refine Quotient.inductionOn component ?_
    intro edge
    rfl

@[simp]
theorem deletedClusterGraphComponentEquivMoleculeComponent_componentOf
    (M : RawIncidence) (hpath : M.LinePathWellFormed)
    (hbottom : M.AtomsHaveTwoBottomPorts) (cluster : M.DeletedCluster) :
    M.deletedClusterGraphComponentEquivMoleculeComponent hpath hbottom
        ((M.deletedClusterGraph hbottom).componentOf cluster) =
      M.deletedClusterToMoleculeComponent cluster :=
  rfl

@[simp]
theorem deletedClusterGraphComponentEquivMoleculeComponent_symm_deletedCluster
    (M : RawIncidence) (hpath : M.LinePathWellFormed)
    (hbottom : M.AtomsHaveTwoBottomPorts) (cluster : M.DeletedCluster) :
    (M.deletedClusterGraphComponentEquivMoleculeComponent hpath hbottom).symm
        (M.deletedClusterToMoleculeComponent cluster) =
      (M.deletedClusterGraph hbottom).componentOf cluster := by
  apply (M.deletedClusterGraphComponentEquivMoleculeComponent
    hpath hbottom).injective
  simp only [Equiv.apply_symm_apply,
    M.deletedClusterGraphComponentEquivMoleculeComponent_componentOf]

@[simp]
theorem deletedClusterGraphComponentEquivMoleculeComponent_symm_componentOfEdge
    (M : RawIncidence) (hpath : M.LinePathWellFormed)
    (hbottom : M.AtomsHaveTwoBottomPorts) (edge : M.Edge) :
    (M.deletedClusterGraphComponentEquivMoleculeComponent hpath hbottom).symm
        (M.moleculeComponentOfEdge edge) =
      (M.deletedClusterGraph hbottom).componentOf
        (M.deletedClusterOfEdge edge) :=
  rfl

/-- The vertex finset of a literal auxiliary graph component is exactly the
finset of deleted clusters contained in its corresponding complete molecule
component. -/
theorem deletedClusterGraph_componentVertices_eq_exactClustersInComponent
    (M : RawIncidence) (hpath : M.LinePathWellFormed)
    (hbottom : M.AtomsHaveTwoBottomPorts)
    (component : (M.deletedClusterGraph hbottom).Component) :
    (M.deletedClusterGraph hbottom).componentVertices component =
      M.exactClustersInComponent
        (M.deletedClusterGraphComponentEquivMoleculeComponent
          hpath hbottom component) := by
  classical
  ext cluster
  rw [(M.deletedClusterGraph hbottom).mem_componentVertices_iff,
    M.mem_exactClustersInComponent_iff]
  constructor
  · intro hcomponent
    rw [← hcomponent]
    rfl
  · intro hcomponent
    apply (M.deletedClusterGraphComponentEquivMoleculeComponent
      hpath hbottom).injective
    simpa only [
      M.deletedClusterGraphComponentEquivMoleculeComponent_componentOf]
      using hcomponent

/-- Corresponding auxiliary and molecule components contain exactly the same
number of all-O-deleted clusters. -/
theorem deletedClusterGraph_componentVertices_card_eq_exactClustersInComponent_card
    (M : RawIncidence) (hpath : M.LinePathWellFormed)
    (hbottom : M.AtomsHaveTwoBottomPorts)
    (component : (M.deletedClusterGraph hbottom).Component) :
    ((M.deletedClusterGraph hbottom).componentVertices component).card =
      (M.exactClustersInComponent
        (M.deletedClusterGraphComponentEquivMoleculeComponent
          hpath hbottom component)).card := by
  rw [M.deletedClusterGraph_componentVertices_eq_exactClustersInComponent
    hpath hbottom component]

end

end RawIncidence

namespace MoleculeData

noncomputable section

/-! ## Bundled well-formed molecule interface -/

/-- For a bundled well-formed molecule, auxiliary graph connectivity is
exactly equality of the containing complete molecule components. -/
theorem WellFormed.deletedClusterGraph_sameComponent_iff_moleculeComponent_eq
    {data : MoleculeData} (h : data.WellFormed)
    (first second : data.incidence.DeletedCluster) :
    (data.incidence.deletedClusterGraph h.atomsHaveTwoBottomPorts).SameComponent
        first second ↔
      data.incidence.deletedClusterToMoleculeComponent first =
        data.incidence.deletedClusterToMoleculeComponent second :=
  data.incidence.deletedClusterGraph_sameComponent_iff_moleculeComponent_eq
    h.linePathWellFormed h.atomsHaveTwoBottomPorts first second

/-- Canonical component equivalence for a bundled well-formed molecule. -/
def WellFormed.deletedClusterGraphComponentEquivMoleculeComponent
    {data : MoleculeData} (h : data.WellFormed) :
    (data.incidence.deletedClusterGraph
      h.atomsHaveTwoBottomPorts).Component ≃
        data.incidence.MoleculeComponent :=
  data.incidence.deletedClusterGraphComponentEquivMoleculeComponent
    h.linePathWellFormed h.atomsHaveTwoBottomPorts

@[simp]
theorem WellFormed.deletedClusterGraphComponentEquiv_componentOf
    {data : MoleculeData} (h : data.WellFormed)
    (cluster : data.incidence.DeletedCluster) :
    h.deletedClusterGraphComponentEquivMoleculeComponent
        ((data.incidence.deletedClusterGraph
          h.atomsHaveTwoBottomPorts).componentOf cluster) =
      data.incidence.deletedClusterToMoleculeComponent cluster :=
  data.incidence.deletedClusterGraphComponentEquivMoleculeComponent_componentOf
    h.linePathWellFormed h.atomsHaveTwoBottomPorts cluster

@[simp]
theorem WellFormed.deletedClusterGraphComponentEquiv_symm_deletedCluster
    {data : MoleculeData} (h : data.WellFormed)
    (cluster : data.incidence.DeletedCluster) :
    h.deletedClusterGraphComponentEquivMoleculeComponent.symm
        (data.incidence.deletedClusterToMoleculeComponent cluster) =
      (data.incidence.deletedClusterGraph
        h.atomsHaveTwoBottomPorts).componentOf cluster :=
  data.incidence.deletedClusterGraphComponentEquivMoleculeComponent_symm_deletedCluster
    h.linePathWellFormed h.atomsHaveTwoBottomPorts cluster

@[simp]
theorem WellFormed.deletedClusterGraphComponentEquiv_symm_componentOfEdge
    {data : MoleculeData} (h : data.WellFormed)
    (edge : data.incidence.Edge) :
    h.deletedClusterGraphComponentEquivMoleculeComponent.symm
        (data.incidence.moleculeComponentOfEdge edge) =
      (data.incidence.deletedClusterGraph
        h.atomsHaveTwoBottomPorts).componentOf
          (data.incidence.deletedClusterOfEdge edge) :=
  data.incidence.deletedClusterGraphComponentEquivMoleculeComponent_symm_componentOfEdge
    h.linePathWellFormed h.atomsHaveTwoBottomPorts edge

/-- The literal graph-component vertex finset is the exact deleted-cluster
fiber of the corresponding complete molecule component. -/
theorem WellFormed.deletedClusterGraph_componentVertices_eq_exactClusters
    {data : MoleculeData} (h : data.WellFormed)
    (component : (data.incidence.deletedClusterGraph
      h.atomsHaveTwoBottomPorts).Component) :
    (data.incidence.deletedClusterGraph
        h.atomsHaveTwoBottomPorts).componentVertices component =
      data.incidence.exactClustersInComponent
        (h.deletedClusterGraphComponentEquivMoleculeComponent component) :=
  data.incidence.deletedClusterGraph_componentVertices_eq_exactClustersInComponent
    h.linePathWellFormed h.atomsHaveTwoBottomPorts component

/-- The corresponding graph vertex fiber and exact deleted-cluster fiber have
the same cardinality. -/
theorem WellFormed.deletedClusterGraph_componentVertices_card_eq_exactClusters_card
    {data : MoleculeData} (h : data.WellFormed)
    (component : (data.incidence.deletedClusterGraph
      h.atomsHaveTwoBottomPorts).Component) :
    ((data.incidence.deletedClusterGraph
        h.atomsHaveTwoBottomPorts).componentVertices component).card =
      (data.incidence.exactClustersInComponent
        (h.deletedClusterGraphComponentEquivMoleculeComponent
          component)).card :=
  data.incidence.deletedClusterGraph_componentVertices_card_eq_exactClustersInComponent_card
    h.linePathWellFormed h.atomsHaveTwoBottomPorts component

end

end MoleculeData

end Boltzmann.Molecule
