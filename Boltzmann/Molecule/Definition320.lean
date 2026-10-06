module

public import Boltzmann.Combinatorics.FiniteMultigraph
public import Boltzmann.Molecule.Clusters
public import Boltzmann.Molecule.Connections
public import Boltzmann.Molecule.Isomorphism

/-!
# The molecule classes in paper Definition 3.20

This file formalizes the representative predicates and equivalence classes in
Definition 3.20.  All layer graphs below are finite undirected multigraphs:
edge identities are retained, so parallel O-atoms, parallel initial links, and
loops contribute separately.  A graph is a forest exactly when its integral
circuit rank `#edge - #vertex + #component` is zero.

The layer `M_k` is represented by `data.layers.atomsAt k`.  Its connected
components are the bond components induced on that atom set.  Particle lines
which cross a layer but meet no atom there are handled by the explicit
`line in r(M_k)` alternatives in clauses (1b), (1d), and (4), rather than
being invented as atom components.

Deleting O-atoms inside one layer is represented by the layer C-skeleton.
Its vertices are the C-atoms in that layer and its edge identities are the
maximal ov-segments whose two retained endpoint slots lie in the layer and
whose intervening O-serial passages all occur in that layer.  This is the
layer-restricted form of Definitions 3.10--3.11 and preserves loops and
parallel bonds literally.

The exact create-an-extra-O-atom operation required for `T_Lambda^err` is
implemented through `OSurgery` in `Definition320TError.lean`.  It is kept in
that separate module to avoid an import cycle.  This foundational file defines
`F_Lambda`, `F_Lambda^err`, `T_Lambda`, and `F_Lambda^trc.err`.

For each layer cluster, the displayed Definition 3.13 integer is derived from
its finite induced bond multigraph.  The generic multigraph theorem proves
both `rho = #bond - #C-atom + 1` and Remark 3.14 nonnegativity, so no extra
membership premise is imposed on Definition 3.20 representatives.
-/

@[expose] public section

namespace Boltzmann.Molecule

noncomputable section

open Boltzmann.Combinatorics

/-! ## Labeled molecule structures and Definition 3.3 equivalence -/

/-- A well-formed molecule with its injective natural-number particle labels. -/
structure LabeledMolecule where
  data : MoleculeData
  wellFormed : data.WellFormed
  labels : LineLabeling data.incidence ℕ

/-- Definition 3.3 equivalence across exact renamings of the underlying
molecule carriers: the complete molecule structure is preserved, and labels
agree on every root particle line. -/
structure LabeledMoleculeIso (source target : LabeledMolecule) where
  dataIso : MoleculeDataIso source.data target.data
  rootLabel_map : ∀ line, source.data.layers.IsRootLine line →
    target.labels (dataIso.incidenceIso.lineEquiv line) = source.labels line

namespace LabeledMoleculeIso

/-- Identity equivalence of a labeled representative. -/
def refl (M : LabeledMolecule) : LabeledMoleculeIso M M where
  dataIso := MoleculeDataIso.refl M.data
  rootLabel_map _ _ := rfl

/-- Symmetry of structure/root-label equivalence. -/
def symm {source target : LabeledMolecule}
    (iso : LabeledMoleculeIso source target) :
    LabeledMoleculeIso target source where
  dataIso := iso.dataIso.symm
  rootLabel_map targetLine htarget := by
    let sourceLine := iso.dataIso.incidenceIso.lineEquiv.symm targetLine
    have hsource : source.data.layers.IsRootLine sourceLine :=
      (iso.dataIso.isRootLine_iff sourceLine).mp (by
        simpa [sourceLine] using htarget)
    have hmap := iso.rootLabel_map sourceLine hsource
    change source.labels
      (iso.dataIso.incidenceIso.lineEquiv.symm targetLine) =
        target.labels targetLine
    simpa [sourceLine] using hmap.symm

/-- Transitivity of structure/root-label equivalence. -/
def trans {first second third : LabeledMolecule}
    (left : LabeledMoleculeIso first second)
    (right : LabeledMoleculeIso second third) :
    LabeledMoleculeIso first third where
  dataIso := left.dataIso.trans right.dataIso
  rootLabel_map line hroot := by
    have hmiddle : second.data.layers.IsRootLine
        (left.dataIso.incidenceIso.lineEquiv line) :=
      (left.dataIso.isRootLine_iff line).mpr hroot
    exact (right.rootLabel_map
      (left.dataIso.incidenceIso.lineEquiv line) hmiddle).trans
        (left.rootLabel_map line hroot)

/-- The root-label field is exactly Definition 3.3's existing
`RootEquivalent` predicate after transporting the source labeling across the
complete structure isomorphism. -/
theorem rootEquivalent {source target : LabeledMolecule}
    (iso : LabeledMoleculeIso source target) :
    RootEquivalent target.data.layers
      (iso.dataIso.transportLabeling source.labels) target.labels := by
  intro targetLine hroot
  let sourceLine := iso.dataIso.incidenceIso.lineEquiv.symm targetLine
  have htarget : iso.dataIso.incidenceIso.lineEquiv sourceLine = targetLine :=
    iso.dataIso.incidenceIso.lineEquiv.apply_symm_apply targetLine
  have hsource : source.data.layers.IsRootLine sourceLine :=
    (iso.dataIso.isRootLine_iff sourceLine).mp (by
      simpa [htarget] using hroot)
  have hmap := iso.rootLabel_map sourceLine hsource
  simpa [MoleculeDataIso.transportLabeling, sourceLine, htarget] using hmap.symm

end LabeledMoleculeIso

/-- The existence relation underlying Definition 3.3 equivalence classes. -/
def LabeledMoleculeEquivalent (source target : LabeledMolecule) : Prop :=
  Nonempty (LabeledMoleculeIso source target)

/-- The Definition 3.3 equivalence relation on all well-formed labeled
representatives, including harmless renaming of their finite identity
carriers. -/
def labeledMoleculeSetoid : Setoid LabeledMolecule where
  r := LabeledMoleculeEquivalent
  iseqv := ⟨fun M => ⟨LabeledMoleculeIso.refl M⟩,
    fun ⟨iso⟩ => ⟨iso.symm⟩,
    fun ⟨left⟩ ⟨right⟩ => ⟨left.trans right⟩⟩

/-! ## Layer components and the layer C-skeleton -/

namespace MoleculeData

/-- C-atoms belonging to one physical layer. -/
abbrev LayerCAtom (data : MoleculeData)
    (layer : AtomLayer data.layers.bounds) :=
  {atom : data.incidence.CAtom //
    data.layers.atomLayer atom.1 = layer}

/-- All C-atoms in one physical layer. -/
def layerCAtomFinset (data : MoleculeData)
    (layer : AtomLayer data.layers.bounds) : Finset (data.LayerCAtom layer) :=
  Finset.univ

/-- Two edge identities are consecutive inside the ov-structure induced on
one layer when they are serial through an O-atom of that same layer. -/
def LayerOSerialAdjacent (data : MoleculeData)
    (layer : AtomLayer data.layers.bounds)
    (first second : data.incidence.Edge) : Prop :=
  ∃ atom : data.incidence.Atom,
    data.layers.atomLayer atom = layer ∧
      data.incidence.atomKind atom = .O ∧
      (data.incidence.SerialAt atom first second ∨
        data.incidence.SerialAt atom second first)

/-- Same-layer O-serial adjacency is symmetric. -/
theorem layerOSerialAdjacent_symm (data : MoleculeData)
    (layer : AtomLayer data.layers.bounds)
    {first second : data.incidence.Edge}
    (hadj : data.LayerOSerialAdjacent layer first second) :
    data.LayerOSerialAdjacent layer second first := by
  rcases hadj with ⟨atom, hatomLayer, hatomKind, hserial | hserial⟩
  · exact ⟨atom, hatomLayer, hatomKind, Or.inr hserial⟩
  · exact ⟨atom, hatomLayer, hatomKind, Or.inl hserial⟩

/-- Two edges lie on the same ov-segment of the induced layer molecule. -/
def SameLayerOvSegment (data : MoleculeData)
    (layer : AtomLayer data.layers.bounds)
    (first second : data.incidence.Edge) : Prop :=
  Relation.EqvGen (data.LayerOSerialAdjacent layer) first second

/-- A deleted-skeleton edge belongs to the induced layer molecule exactly
when every retained C-endpoint belongs to that layer and its preserved
ov-segment is generated only by O-atoms in that layer. -/
def IsLayerCSkeletonEdge (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    (edge : data.incidence.CSkeletonEdge) : Prop :=
  (∀ atom ∈ data.incidence.cSkeletonEndpoints h.linePathWellFormed edge,
    data.layers.atomLayer atom.1 = layer) ∧
  data.SameLayerOvSegment layer
    (data.incidence.orientedCSkeletonEdge
      h.linePathWellFormed edge).firstEdge
    (data.incidence.orientedCSkeletonEdge
      h.linePathWellFormed edge).lastEdge

/-- A bond of the deleted skeleton belongs to the induced layer molecule
when its underlying preserved edge does.  The two endpoint slots may carry
the same atom identity in the loop case. -/
def IsLayerCSkeletonBond (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    (bond : data.incidence.CSkeletonBond h.linePathWellFormed) : Prop :=
  data.IsLayerCSkeletonEdge h layer bond.1

/-- Bond identities of the all-O-deleted molecule induced on one layer. -/
abbrev LayerCSkeletonBond (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds) :=
  {bond : data.incidence.CSkeletonBond h.linePathWellFormed //
    data.IsLayerCSkeletonBond h layer bond}

noncomputable instance layerCSkeletonBondFintype (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds) :
    Fintype (data.LayerCSkeletonBond h layer) :=
  Fintype.ofFinite _

/-- All layer C-skeleton bond identities. -/
def layerCSkeletonBondFinset (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds) :
    Finset (data.LayerCSkeletonBond h layer) :=
  Finset.univ

/-- Each boundary side of a deleted-skeleton bond contains exactly one
retained C-atom.  The two equalities count endpoint slots separately, so they
also hold when both slots carry the same atom identity. -/
theorem layerCSkeletonBond_boundary_cards (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    (bond : data.LayerCSkeletonBond h layer) :
    let segment := data.incidence.orientedCSkeletonEdge
      h.linePathWellFormed bond.1.1
    (data.incidence.cAtomsAtEdgeSide segment.firstEdge .top).card = 1 ∧
      (data.incidence.cAtomsAtEdgeSide segment.lastEdge .bottom).card = 1 := by
  let segment := data.incidence.orientedCSkeletonEdge
    h.linePathWellFormed bond.1.1
  have hslots : data.incidence.cSkeletonEndpointSlotNumber
      h.linePathWellFormed bond.1.1 = 2 :=
    (data.incidence.cSkeletonEdgeForm_eq_bond_iff
      h.linePathWellFormed bond.1.1).mp bond.1.2
  have hlower := data.incidence.card_cAtomsAtEdgeSide_le_one
    h.linePathWellFormed segment.firstEdge .top
  have hupper := data.incidence.card_cAtomsAtEdgeSide_le_one
    h.linePathWellFormed segment.lastEdge .bottom
  change
    (data.incidence.cAtomsAtEdgeSide segment.firstEdge .top).card = 1 ∧
      (data.incidence.cAtomsAtEdgeSide segment.lastEdge .bottom).card = 1
  change
    (data.incidence.cAtomsAtEdgeSide segment.firstEdge .top).card +
      (data.incidence.cAtomsAtEdgeSide segment.lastEdge .bottom).card = 2
    at hslots
  omega

/-- The retained C-atom occupying the lower boundary slot of a layer bond. -/
noncomputable def layerCSkeletonBondLowerCAtom (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    (bond : data.LayerCSkeletonBond h layer) : data.incidence.CAtom :=
  let segment := data.incidence.orientedCSkeletonEdge
    h.linePathWellFormed bond.1.1
  Classical.choose ((Finset.card_pos (s := data.incidence.cAtomsAtEdgeSide segment.firstEdge .top)).mp (by
    rw [(data.layerCSkeletonBond_boundary_cards h layer bond).1]
    omega))

/-- The retained C-atom occupying the upper boundary slot of a layer bond. -/
noncomputable def layerCSkeletonBondUpperCAtom (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    (bond : data.LayerCSkeletonBond h layer) : data.incidence.CAtom :=
  let segment := data.incidence.orientedCSkeletonEdge
    h.linePathWellFormed bond.1.1
  Classical.choose ((Finset.card_pos (s := data.incidence.cAtomsAtEdgeSide segment.lastEdge .bottom)).mp (by
    rw [(data.layerCSkeletonBond_boundary_cards h layer bond).2]
    omega))

theorem layerCSkeletonBondLowerCAtom_mem (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    (bond : data.LayerCSkeletonBond h layer) :
    let segment := data.incidence.orientedCSkeletonEdge
      h.linePathWellFormed bond.1.1
    data.layerCSkeletonBondLowerCAtom h layer bond ∈
      data.incidence.cAtomsAtEdgeSide segment.firstEdge .top := by
  exact Classical.choose_spec ((Finset.card_pos (s := data.incidence.cAtomsAtEdgeSide
    (data.incidence.orientedCSkeletonEdge h.linePathWellFormed bond.1.1).firstEdge .top)).mp (by
    rw [(data.layerCSkeletonBond_boundary_cards h layer bond).1]
    omega))

theorem layerCSkeletonBondUpperCAtom_mem (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    (bond : data.LayerCSkeletonBond h layer) :
    let segment := data.incidence.orientedCSkeletonEdge
      h.linePathWellFormed bond.1.1
    data.layerCSkeletonBondUpperCAtom h layer bond ∈
      data.incidence.cAtomsAtEdgeSide segment.lastEdge .bottom := by
  exact Classical.choose_spec ((Finset.card_pos (s := data.incidence.cAtomsAtEdgeSide
    (data.incidence.orientedCSkeletonEdge h.linePathWellFormed bond.1.1).lastEdge .bottom)).mp (by
    rw [(data.layerCSkeletonBond_boundary_cards h layer bond).2]
    omega))

/-- The lower endpoint, lifted to the layer-C-atom carrier. -/
noncomputable def layerCSkeletonBondLowerEndpoint (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    (bond : data.LayerCSkeletonBond h layer) : data.LayerCAtom layer :=
  ⟨data.layerCSkeletonBondLowerCAtom h layer bond, bond.2.1 _ (by
    rw [data.incidence.mem_cSkeletonEndpoints]
    exact Or.inl ((data.incidence.mem_cAtomsAtEdgeSide _ _ _).mp
      (data.layerCSkeletonBondLowerCAtom_mem h layer bond)))⟩

/-- The upper endpoint, lifted to the layer-C-atom carrier. -/
noncomputable def layerCSkeletonBondUpperEndpoint (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    (bond : data.LayerCSkeletonBond h layer) : data.LayerCAtom layer :=
  ⟨data.layerCSkeletonBondUpperCAtom h layer bond, bond.2.1 _ (by
    rw [data.incidence.mem_cSkeletonEndpoints]
    exact Or.inr ((data.incidence.mem_cAtomsAtEdgeSide _ _ _).mp
      (data.layerCSkeletonBondUpperCAtom_mem h layer bond)))⟩

/-- The layer C-skeleton as a finite multigraph.  The edge carrier retains
the identity of every maximal ov-segment, including loops and parallel
bonds. -/
def layerCSkeletonMultigraph (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds) :
    FiniteUndirectedMultigraph
      (data.LayerCAtom layer) (data.LayerCSkeletonBond h layer) where
  endpoints := fun bond => Sym2.mk
    (data.layerCSkeletonBondLowerEndpoint h layer bond)
    (data.layerCSkeletonBondUpperEndpoint h layer bond)

/-- Two distinct retained endpoints of one layer bond are precisely the two
endpoint slots of that bond, in one of the two possible orders. -/
theorem layerCSkeletonMultigraph_connects_of_mem_endpoints
    (data : MoleculeData) (h : data.WellFormed)
    (layer : AtomLayer data.layers.bounds)
    (bond : data.LayerCSkeletonBond h layer)
    {first second : data.LayerCAtom layer}
    (hfirst : first.1 ∈ data.incidence.cSkeletonEndpoints
      h.linePathWellFormed bond.1.1)
    (hsecond : second.1 ∈ data.incidence.cSkeletonEndpoints
      h.linePathWellFormed bond.1.1)
    (hne : first ≠ second) :
    (data.layerCSkeletonMultigraph h layer).Connects bond first second := by
  let segment := data.incidence.orientedCSkeletonEdge
    h.linePathWellFormed bond.1.1
  have hlower : data.incidence.EdgeAtAtomOnSide
      (data.layerCSkeletonBondLowerEndpoint h layer bond).1.1 .top
      segment.firstEdge :=
    (data.incidence.mem_cAtomsAtEdgeSide _ _ _).mp
      (data.layerCSkeletonBondLowerCAtom_mem h layer bond)
  have hupper : data.incidence.EdgeAtAtomOnSide
      (data.layerCSkeletonBondUpperEndpoint h layer bond).1.1 .bottom
      segment.lastEdge :=
    (data.incidence.mem_cAtomsAtEdgeSide _ _ _).mp
      (data.layerCSkeletonBondUpperCAtom_mem h layer bond)
  rw [data.incidence.mem_cSkeletonEndpoints] at hfirst hsecond
  rcases hfirst with hfirstLower | hfirstUpper <;>
    rcases hsecond with hsecondLower | hsecondUpper
  · exact False.elim (hne (Subtype.ext (Subtype.ext
      (h.linePathWellFormed.eq_atom_of_edgeAtAtomOnSide
        hfirstLower hsecondLower))))
  · have hfirstEq : first =
        data.layerCSkeletonBondLowerEndpoint h layer bond :=
      Subtype.ext (Subtype.ext
        (h.linePathWellFormed.eq_atom_of_edgeAtAtomOnSide
          hfirstLower hlower))
    have hsecondEq : second =
        data.layerCSkeletonBondUpperEndpoint h layer bond :=
      Subtype.ext (Subtype.ext
        (h.linePathWellFormed.eq_atom_of_edgeAtAtomOnSide
          hsecondUpper hupper))
    change Sym2.mk
      (data.layerCSkeletonBondLowerEndpoint h layer bond)
      (data.layerCSkeletonBondUpperEndpoint h layer bond) =
        Sym2.mk first second
    rw [hfirstEq, hsecondEq]
  · have hfirstEq : first =
        data.layerCSkeletonBondUpperEndpoint h layer bond :=
      Subtype.ext (Subtype.ext
        (h.linePathWellFormed.eq_atom_of_edgeAtAtomOnSide
          hfirstUpper hupper))
    have hsecondEq : second =
        data.layerCSkeletonBondLowerEndpoint h layer bond :=
      Subtype.ext (Subtype.ext
        (h.linePathWellFormed.eq_atom_of_edgeAtAtomOnSide
          hsecondLower hlower))
    change Sym2.mk
      (data.layerCSkeletonBondLowerEndpoint h layer bond)
      (data.layerCSkeletonBondUpperEndpoint h layer bond) =
        Sym2.mk first second
    rw [hfirstEq, hsecondEq]
    exact Sym2.eq_swap
  · exact False.elim (hne (Subtype.ext (Subtype.ext
      (h.linePathWellFormed.eq_atom_of_edgeAtAtomOnSide
        hfirstUpper hsecondUpper))))

/-- Adjacency of retained C-atoms after deleting every O-atom inside a fixed
layer.  It is induced by literal layer-bond identities. -/
def LayerCSkeletonAdjacent (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds) :=
  (data.layerCSkeletonMultigraph h layer).Adjacent

/-- Layer C-skeleton adjacency is symmetric. -/
theorem layerCSkeletonAdjacent_symm (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    {first second : data.LayerCAtom layer}
    (hadj : data.LayerCSkeletonAdjacent h layer first second) :
    data.LayerCSkeletonAdjacent h layer second first := by
  exact (data.layerCSkeletonMultigraph h layer).adjacent_symm hadj

/-- Component setoid of the layer C-skeleton. -/
def layerClusterSetoid (data : MoleculeData) (h : data.WellFormed)
    (layer : AtomLayer data.layers.bounds) :
    Setoid (data.LayerCAtom layer) :=
  (data.layerCSkeletonMultigraph h layer).componentSetoid

/-- A cluster of the induced layer molecule in Definition 3.20. -/
abbrev LayerCluster (data : MoleculeData) (h : data.WellFormed)
    (layer : AtomLayer data.layers.bounds) :=
  (data.layerCSkeletonMultigraph h layer).Component

noncomputable instance layerClusterFintype (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds) :
    Fintype (data.LayerCluster h layer) :=
  Fintype.ofFinite _

/-- The layer cluster containing a retained C-atom. -/
def layerClusterOf (data : MoleculeData) (h : data.WellFormed)
    (layer : AtomLayer data.layers.bounds) (atom : data.LayerCAtom layer) :
    data.LayerCluster h layer :=
  (data.layerCSkeletonMultigraph h layer).componentOf atom

/-- Equality of layer-cluster constructors is precisely C-skeleton
connectivity in the induced layer molecule. -/
theorem layerClusterOf_eq_iff (data : MoleculeData) (h : data.WellFormed)
    (layer : AtomLayer data.layers.bounds)
    (first second : data.LayerCAtom layer) :
    data.layerClusterOf h layer first = data.layerClusterOf h layer second ↔
      Relation.EqvGen (data.LayerCSkeletonAdjacent h layer) first second := by
  change (data.layerCSkeletonMultigraph h layer).componentOf first =
      (data.layerCSkeletonMultigraph h layer).componentOf second ↔
    (data.layerCSkeletonMultigraph h layer).SameComponent first second
  exact (data.layerCSkeletonMultigraph h layer).componentOf_eq_iff first second

/-- Every layer cluster identity. -/
def layerClusterFinset (data : MoleculeData) (h : data.WellFormed)
    (layer : AtomLayer data.layers.bounds) :
    Finset (data.LayerCluster h layer) :=
  Finset.univ

/-- The C-atoms in one layer cluster. -/
def layerClusterCAtoms (data : MoleculeData) (h : data.WellFormed)
    (layer : AtomLayer data.layers.bounds)
    (cluster : data.LayerCluster h layer) :
    Finset (data.LayerCAtom layer) := by
  classical
  exact Finset.univ.filter fun atom =>
    data.layerClusterOf h layer atom = cluster

@[simp] theorem mem_layerClusterCAtoms (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    (cluster : data.LayerCluster h layer) (atom : data.LayerCAtom layer) :
    atom ∈ data.layerClusterCAtoms h layer cluster ↔
      data.layerClusterOf h layer atom = cluster := by
  simp [layerClusterCAtoms]

/-- Raw atom identities in a layer cluster. -/
def layerClusterAtoms (data : MoleculeData) (h : data.WellFormed)
    (layer : AtomLayer data.layers.bounds)
    (cluster : data.LayerCluster h layer) : Finset data.incidence.Atom :=
  (data.layerClusterCAtoms h layer cluster).image fun atom => atom.1.1

/-- Particle lines in one layer cluster. -/
def layerClusterLines (data : MoleculeData) (h : data.WellFormed)
    (layer : AtomLayer data.layers.bounds)
    (cluster : data.LayerCluster h layer) : Finset data.incidence.Line := by
  classical
  exact data.incidence.lineFinset.filter fun line =>
    ∃ atom ∈ data.layerClusterCAtoms h layer cluster,
      data.incidence.AtomOnLine atom.1.1 line

/-- Paper notation `|M_j|_p` for a cluster in a layer molecule. -/
def layerClusterParticleNumber (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    (cluster : data.LayerCluster h layer) : ℕ :=
  (data.layerClusterLines h layer cluster).card

/-- The two endpoint slots of every layer bond belong to the same layer
cluster. -/
theorem layerCSkeletonBond_endpoints_sameCluster (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    (bond : data.LayerCSkeletonBond h layer) :
    data.layerClusterOf h layer
        (data.layerCSkeletonBondLowerEndpoint h layer bond) =
      data.layerClusterOf h layer
        (data.layerCSkeletonBondUpperEndpoint h layer bond) := by
  rw [data.layerClusterOf_eq_iff h layer]
  exact Relation.EqvGen.rel _ _ ⟨bond, rfl⟩

/-- Layer C-skeleton bonds belonging to one cluster.  The lower endpoint is
used to select the component; the preceding theorem proves that the upper
endpoint belongs to the same component. -/
def layerClusterBonds (data : MoleculeData) (h : data.WellFormed)
    (layer : AtomLayer data.layers.bounds)
    (cluster : data.LayerCluster h layer) :
    Finset (data.LayerCSkeletonBond h layer) := by
  classical
  exact Finset.univ.filter fun bond =>
    data.layerClusterOf h layer
      (data.layerCSkeletonBondLowerEndpoint h layer bond) = cluster

/-- C-atom identities in one fixed layer cluster. -/
abbrev LayerClusterCAtom (data : MoleculeData) (h : data.WellFormed)
    (layer : AtomLayer data.layers.bounds)
    (cluster : data.LayerCluster h layer) :=
  {atom : data.LayerCAtom layer //
    data.layerClusterOf h layer atom = cluster}

/-- Bond identities in one fixed layer cluster. -/
abbrev LayerClusterBond (data : MoleculeData) (h : data.WellFormed)
    (layer : AtomLayer data.layers.bounds)
    (cluster : data.LayerCluster h layer) :=
  {bond : data.LayerCSkeletonBond h layer //
    data.layerClusterOf h layer
      (data.layerCSkeletonBondLowerEndpoint h layer bond) = cluster}

noncomputable instance layerClusterCAtomFintype (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    (cluster : data.LayerCluster h layer) :
    Fintype (data.LayerClusterCAtom h layer cluster) :=
  Fintype.ofFinite _

noncomputable instance layerClusterBondFintype (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    (cluster : data.LayerCluster h layer) :
    Fintype (data.LayerClusterBond h layer cluster) :=
  Fintype.ofFinite _

/-- The literal bond multigraph induced on one layer cluster. -/
def layerClusterBondMultigraph (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    (cluster : data.LayerCluster h layer) :
    FiniteUndirectedMultigraph
      (data.LayerClusterCAtom h layer cluster)
      (data.LayerClusterBond h layer cluster) where
  endpoints := fun bond => Sym2.mk
    ⟨data.layerCSkeletonBondLowerEndpoint h layer bond.1, bond.2⟩
    ⟨data.layerCSkeletonBondUpperEndpoint h layer bond.1,
      (data.layerCSkeletonBond_endpoints_sameCluster
        h layer bond.1).symm.trans bond.2⟩

/-- An original layer-bond adjacency whose endpoints lie in one cluster
lifts to adjacency in that cluster's induced multigraph. -/
theorem layerClusterBondMultigraph_adjacent_of_layerAdjacent
    (data : MoleculeData) (h : data.WellFormed)
    (layer : AtomLayer data.layers.bounds)
    (cluster : data.LayerCluster h layer)
    {first second : data.LayerCAtom layer}
    (hfirst : data.layerClusterOf h layer first = cluster)
    (hsecond : data.layerClusterOf h layer second = cluster)
    (hadj : data.LayerCSkeletonAdjacent h layer first second) :
    (data.layerClusterBondMultigraph h layer cluster).Adjacent
      ⟨first, hfirst⟩ ⟨second, hsecond⟩ := by
  rcases hadj with ⟨bond, hconnects⟩
  have hcanonical : (data.layerCSkeletonMultigraph h layer).Connects bond
      (data.layerCSkeletonBondLowerEndpoint h layer bond)
      (data.layerCSkeletonBondUpperEndpoint h layer bond) := rfl
  rcases hconnects.order_eq_or_swap hcanonical with horder | horder
  · let clusterBond : data.LayerClusterBond h layer cluster :=
      ⟨bond, congrArg (data.layerClusterOf h layer) horder.1.symm |>.trans
        hfirst⟩
    refine ⟨clusterBond, ?_⟩
    change Sym2.mk
      (⟨data.layerCSkeletonBondLowerEndpoint h layer bond, _⟩ :
        data.LayerClusterCAtom h layer cluster)
      ⟨data.layerCSkeletonBondUpperEndpoint h layer bond, _⟩ =
      Sym2.mk ⟨first, hfirst⟩ ⟨second, hsecond⟩
    apply Sym2.eq_iff.mpr
    exact Or.inl ⟨Subtype.ext horder.1.symm, Subtype.ext horder.2.symm⟩
  · let clusterBond : data.LayerClusterBond h layer cluster :=
      ⟨bond, congrArg (data.layerClusterOf h layer) horder.2.symm |>.trans
        hsecond⟩
    refine ⟨clusterBond, ?_⟩
    change Sym2.mk
      (⟨data.layerCSkeletonBondLowerEndpoint h layer bond, _⟩ :
        data.LayerClusterCAtom h layer cluster)
      ⟨data.layerCSkeletonBondUpperEndpoint h layer bond, _⟩ =
      Sym2.mk ⟨first, hfirst⟩ ⟨second, hsecond⟩
    apply Sym2.eq_iff.mpr
    exact Or.inr ⟨Subtype.ext horder.2.symm, Subtype.ext horder.1.symm⟩

/-- Connectivity in the full layer skeleton lifts to connectivity inside a
fixed component. -/
theorem layerClusterBondMultigraph_sameComponent_of_layerSameComponent
    (data : MoleculeData) (h : data.WellFormed)
    (layer : AtomLayer data.layers.bounds)
    (cluster : data.LayerCluster h layer)
    {first second : data.LayerCAtom layer}
    (hsame : (data.layerCSkeletonMultigraph h layer).SameComponent
      first second) :
    ∀ (hfirst : data.layerClusterOf h layer first = cluster)
      (hsecond : data.layerClusterOf h layer second = cluster),
      (data.layerClusterBondMultigraph h layer cluster).SameComponent
        ⟨first, hfirst⟩ ⟨second, hsecond⟩ := by
  induction hsame with
  | rel x y hxy =>
      intro hx hy
      exact Relation.EqvGen.rel _ _
        (data.layerClusterBondMultigraph_adjacent_of_layerAdjacent
          h layer cluster hx hy hxy)
  | refl x =>
      intro hx hy
      have hvertices : (⟨x, hx⟩ : data.LayerClusterCAtom h layer cluster) =
          ⟨x, hy⟩ := Subtype.ext rfl
      rw [hvertices]
      exact Relation.EqvGen.refl _
  | symm x y hxy ih =>
      intro hy hx
      exact Relation.EqvGen.symm _ _ (ih hx hy)
  | trans x y z hxy hyz ihxy ihyz =>
      intro hx hz
      have hy : data.layerClusterOf h layer y = cluster := by
        have hcomponents : data.layerClusterOf h layer x =
            data.layerClusterOf h layer y :=
          (data.layerClusterOf_eq_iff h layer x y).mpr hxy
        exact hcomponents.symm.trans hx
      exact Relation.EqvGen.trans _ _ _ (ihxy hx hy) (ihyz hy hz)

/-- Every two C-atoms of one layer cluster remain connected in its induced
bond multigraph. -/
theorem layerClusterBondMultigraph_connected (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    (cluster : data.LayerCluster h layer)
    (first second : data.LayerClusterCAtom h layer cluster) :
    (data.layerClusterBondMultigraph h layer cluster).SameComponent
      first second := by
  have hsame : (data.layerCSkeletonMultigraph h layer).SameComponent
      first.1 second.1 :=
    (data.layerClusterOf_eq_iff h layer first.1 second.1).mp
      (first.2.trans second.2.symm)
  exact data.layerClusterBondMultigraph_sameComponent_of_layerSameComponent
    h layer cluster hsame first.2 second.2

/-- The induced bond multigraph of one layer cluster has exactly one
connected component. -/
theorem layerClusterBondMultigraph_component_card (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    (cluster : data.LayerCluster h layer) :
    Fintype.card
      (data.layerClusterBondMultigraph h layer cluster).Component = 1 := by
  rw [Fintype.card_eq_one_iff]
  let representative : data.LayerCAtom layer :=
    (data.layerCSkeletonMultigraph h layer).componentRepresentative cluster
  have hrepresentative : data.layerClusterOf h layer representative =
      cluster := Quotient.out_eq cluster
  let root : data.LayerClusterCAtom h layer cluster :=
    ⟨representative, hrepresentative⟩
  refine ⟨(data.layerClusterBondMultigraph h layer cluster).componentOf root,
    ?_⟩
  intro component
  refine Quotient.inductionOn component ?_
  intro vertex
  exact (data.layerClusterBondMultigraph h layer cluster).componentOf_eq_iff
    vertex root |>.mpr
      (data.layerClusterBondMultigraph_connected
        h layer cluster vertex root)

theorem card_layerClusterCAtom (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    (cluster : data.LayerCluster h layer) :
    Fintype.card (data.LayerClusterCAtom h layer cluster) =
      (data.layerClusterCAtoms h layer cluster).card := by
  exact Fintype.card_of_subtype
    (data.layerClusterCAtoms h layer cluster) (by simp)

theorem card_layerClusterBond (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    (cluster : data.LayerCluster h layer) :
    Fintype.card (data.LayerClusterBond h layer cluster) =
      (data.layerClusterBonds h layer cluster).card := by
  exact Fintype.card_of_subtype
    (data.layerClusterBonds h layer cluster) (by
      intro bond
      simp [layerClusterBonds])

/-- Definition 3.13 applied to one connected layer cluster, through its
literal finite multigraph. -/
def layerClusterRecollisionNumber (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    (cluster : data.LayerCluster h layer) : ℤ :=
  (data.layerClusterBondMultigraph h layer cluster).circuitRank

/-- The displayed value is literally Definition 3.13's
`#bond - #atom + #component` formula; a `LayerCluster` is one connected
component, hence its component term is `1`. -/
theorem layerClusterRecollisionNumber_eq_card_excess
    (data : MoleculeData) (h : data.WellFormed)
    (layer : AtomLayer data.layers.bounds)
    (cluster : data.LayerCluster h layer) :
    data.layerClusterRecollisionNumber h layer cluster =
      ((data.layerClusterBonds h layer cluster).card : ℤ) -
        ((data.layerClusterCAtoms h layer cluster).card : ℤ) + 1 :=
by
  unfold layerClusterRecollisionNumber
  rw [FiniteUndirectedMultigraph.circuitRank,
    data.card_layerClusterBond h layer cluster,
    data.card_layerClusterCAtom h layer cluster,
    data.layerClusterBondMultigraph_component_card h layer cluster]
  simp

/-- Remark 3.14 for every cluster of the layer-deleted C-skeleton. -/
theorem layerClusterRecollisionNumber_nonneg (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    (cluster : data.LayerCluster h layer) :
    0 ≤ data.layerClusterRecollisionNumber h layer cluster :=
  (data.layerClusterBondMultigraph h layer cluster).circuitRank_nonneg

/-- Explicit edge-identity-preserving forest predicate for the deleted
C-skeleton inside one layer cluster. -/
def LayerClusterBondGraphIsForest (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    (cluster : data.LayerCluster h layer) : Prop :=
  (data.layerClusterBondMultigraph h layer cluster).IsForest

/-- A layer cluster has recollision number zero exactly when its literal bond
multigraph is a forest. -/
theorem layerClusterRecollisionNumber_eq_zero_iff_isForest
    (data : MoleculeData) (h : data.WellFormed)
    (layer : AtomLayer data.layers.bounds)
    (cluster : data.LayerCluster h layer) :
    data.layerClusterRecollisionNumber h layer cluster = 0 ↔
      data.LayerClusterBondGraphIsForest h layer cluster :=
  (data.layerClusterBondMultigraph h layer cluster).circuitRank_eq_zero_iff_isForest

/-- The atom-bond components of `M_k`. -/
abbrev LayerComponent (data : MoleculeData)
    (layer : AtomLayer data.layers.bounds) :=
  data.incidence.BondComponent (data.layers.atomsAt layer)

noncomputable instance layerComponentFintype (data : MoleculeData)
    (layer : AtomLayer data.layers.bounds) :
    Fintype (data.LayerComponent layer) :=
  Fintype.ofFinite _

/-- All atom-bond components of one layer. -/
def layerComponentFinset (data : MoleculeData)
    (layer : AtomLayer data.layers.bounds) :
    Finset (data.LayerComponent layer) :=
  Finset.univ

/-- An atom in `M_k` belongs to a specified induced component. -/
def AtomBelongsToLayerComponent (data : MoleculeData)
    (layer : AtomLayer data.layers.bounds)
    (component : data.LayerComponent layer) (atom : data.incidence.Atom) :
    Prop :=
  ∃ hAtom : atom ∈ data.layers.atomsAt layer,
    data.incidence.atomBondComponent (data.layers.atomsAt layer)
      ⟨atom, hAtom⟩ = component

/-- A particle line meets a specified component of `M_k`. -/
def LineMeetsLayerComponent (data : MoleculeData)
    (layer : AtomLayer data.layers.bounds)
    (component : data.LayerComponent layer)
    (line : data.incidence.Line) : Prop :=
  ∃ atom : data.incidence.Atom,
    data.AtomBelongsToLayerComponent layer component atom ∧
      data.incidence.AtomOnLine atom line

/-- A layer cluster lies in a component when one of its retained C-atoms lies
in that component. -/
def LayerClusterMeetsComponent (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    (cluster : data.LayerCluster h layer)
    (component : data.LayerComponent layer) : Prop :=
  ∃ atom ∈ data.layerClusterCAtoms h layer cluster,
    data.AtomBelongsToLayerComponent layer component atom.1.1

/-- Number of clusters contained in one component of `M_k`. -/
def layerComponentClusterNumber (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    (component : data.LayerComponent layer) : ℕ := by
  classical
  exact ((data.layerClusterFinset h layer).filter fun cluster =>
    data.LayerClusterMeetsComponent h layer cluster component).card

/-! ## The two multigraph forest conditions in Definition 3.20(1c) -/

/-- O-atoms belonging to one physical layer. -/
abbrev LayerOAtom (data : MoleculeData)
    (layer : AtomLayer data.layers.bounds) :=
  {atom : data.incidence.OAtom //
    data.layers.atomLayer atom.1 = layer}

/-- A branch edge reaches a retained C-endpoint through O-serial passages
inside one layer.  The endpoint may occupy either boundary of the ambient
maximal ov-segment; the other boundary need not lie in this layer. -/
def LayerBranchReachesCAtom (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    (lower : data.incidence.Edge)
    (segment : data.incidence.CSkeletonEdge)
    (cAtom : data.LayerCAtom layer) : Prop :=
  let oriented := data.incidence.orientedCSkeletonEdge
    h.linePathWellFormed segment
  (data.incidence.EdgeAtAtomOnSide cAtom.1.1 .top oriented.firstEdge ∧
      data.SameLayerOvSegment layer lower oriented.firstEdge) ∨
    (data.incidence.EdgeAtAtomOnSide cAtom.1.1 .bottom oriented.lastEdge ∧
      data.SameLayerOvSegment layer lower oriented.lastEdge)

/-- One serial branch through a layer O-atom meets a specified layer cluster.
Only the path from the branch to the met C-endpoint is layer-restricted, so a
one-ended layer branch is not lost merely because the opposite endpoint of
its ambient global ov-segment lies in another layer. -/
def LayerOLineBranchMeetsCluster (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    (atom : data.LayerOAtom layer) (line : data.incidence.Line)
    (cluster : data.LayerCluster h layer) : Prop :=
  ∃ lower upper : data.incidence.Edge,
    data.incidence.SerialAt atom.1.1 lower upper ∧
      data.incidence.lineOfEdge lower = line ∧
      ∃ cAtom : data.LayerCAtom layer,
        data.layerClusterOf h layer cAtom = cluster ∧
          data.LayerBranchReachesCAtom h layer lower
            (data.incidence.maximalOvSegmentOf lower) cAtom

/-- Meeting a layer cluster certifies the underlying serial branch through
the O-atom. -/
theorem LayerOLineBranchMeetsCluster.toOLineBranch
    {data : MoleculeData} {h : data.WellFormed}
    {layer : AtomLayer data.layers.bounds} {atom : data.LayerOAtom layer}
    {line : data.incidence.Line} {cluster : data.LayerCluster h layer}
    (hmeets : data.LayerOLineBranchMeetsCluster h layer atom line cluster) :
    data.incidence.OLineBranch atom.1 line := by
  rcases hmeets with
    ⟨lower, upper, hserial, hline, cAtom, hcluster, hreach⟩
  exact ⟨lower, upper, hserial, hline⟩

/-- A fixed serial branch through a layer O-atom meets at most one layer
cluster. -/
theorem layerOLineBranchMeetsCluster_unique (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    (atom : data.LayerOAtom layer) (line : data.incidence.Line)
    {first second : data.LayerCluster h layer}
    (hfirst : data.LayerOLineBranchMeetsCluster h layer atom line first)
    (hsecond : data.LayerOLineBranchMeetsCluster h layer atom line second) :
    first = second := by
  rcases hfirst with
    ⟨lower₁, upper₁, hserial₁, hline₁, cAtom₁, hcluster₁, hreach₁⟩
  rcases hsecond with
    ⟨lower₂, upper₂, hserial₂, hline₂, cAtom₂, hcluster₂, hreach₂⟩
  have hedges := data.incidence.serialAt_edges_eq_of_same_atom_line
    h.linePathWellFormed hline₁ hline₂ hserial₁ hserial₂
  rcases hedges with ⟨rfl, rfl⟩
  let segment := data.incidence.maximalOvSegmentOf lower₁
  let oriented := data.incidence.orientedCSkeletonEdge
    h.linePathWellFormed segment
  change
    (data.incidence.EdgeAtAtomOnSide cAtom₁.1.1 .top oriented.firstEdge ∧
        data.SameLayerOvSegment layer lower₁ oriented.firstEdge) ∨
      (data.incidence.EdgeAtAtomOnSide cAtom₁.1.1 .bottom oriented.lastEdge ∧
        data.SameLayerOvSegment layer lower₁ oriented.lastEdge)
    at hreach₁
  change
    (data.incidence.EdgeAtAtomOnSide cAtom₂.1.1 .top oriented.firstEdge ∧
        data.SameLayerOvSegment layer lower₁ oriented.firstEdge) ∨
      (data.incidence.EdgeAtAtomOnSide cAtom₂.1.1 .bottom oriented.lastEdge ∧
        data.SameLayerOvSegment layer lower₁ oriented.lastEdge)
    at hreach₂
  have hendpoint₁ : cAtom₁.1 ∈ data.incidence.cSkeletonEndpoints
      h.linePathWellFormed segment := by
    rw [data.incidence.mem_cSkeletonEndpoints]
    exact hreach₁.imp And.left And.left
  have hendpoint₂ : cAtom₂.1 ∈ data.incidence.cSkeletonEndpoints
      h.linePathWellFormed segment := by
    rw [data.incidence.mem_cSkeletonEndpoints]
    exact hreach₂.imp And.left And.left
  have hclusters : data.layerClusterOf h layer cAtom₁ =
      data.layerClusterOf h layer cAtom₂ := by
    by_cases hEq : cAtom₁ = cAtom₂
    · exact congrArg (data.layerClusterOf h layer) hEq
    · have hcard : 1 < (data.incidence.cSkeletonEndpoints
          h.linePathWellFormed segment).card :=
        Finset.one_lt_card.mpr
          ⟨cAtom₁.1, hendpoint₁, cAtom₂.1, hendpoint₂,
            fun hAtoms => hEq (Subtype.ext hAtoms)⟩
      have hcardSlot :=
        data.incidence.card_cSkeletonEndpoints_le_endpointSlotNumber
          h.linePathWellFormed segment
      have hslotLe :=
        data.incidence.cSkeletonEndpointSlotNumber_le_two
          h.linePathWellFormed segment
      have hslots : data.incidence.cSkeletonEndpointSlotNumber
          h.linePathWellFormed segment = 2 := by omega
      let rawBond : data.incidence.CSkeletonBond h.linePathWellFormed :=
        ⟨segment,
          (data.incidence.cSkeletonEdgeForm_eq_bond_iff
            h.linePathWellFormed segment).mpr hslots⟩
      have connectOfLayerEdge
          (hall : ∀ cAtom ∈ data.incidence.cSkeletonEndpoints
            h.linePathWellFormed segment,
            data.layers.atomLayer cAtom.1 = layer)
          (hinternal : data.SameLayerOvSegment layer
            oriented.firstEdge oriented.lastEdge) :
          data.layerClusterOf h layer cAtom₁ =
            data.layerClusterOf h layer cAtom₂ := by
        let layerBond : data.LayerCSkeletonBond h layer :=
          ⟨rawBond, ⟨hall, hinternal⟩⟩
        rw [data.layerClusterOf_eq_iff h layer]
        exact Relation.EqvGen.rel _ _ ⟨layerBond,
          data.layerCSkeletonMultigraph_connects_of_mem_endpoints
            h layer layerBond hendpoint₁ hendpoint₂ hEq⟩
      rcases hreach₁ with hfirstLower | hfirstUpper <;>
        rcases hreach₂ with hsecondLower | hsecondUpper
      · exact False.elim (hEq (Subtype.ext (Subtype.ext
          (h.linePathWellFormed.eq_atom_of_edgeAtAtomOnSide
            hfirstLower.1 hsecondLower.1))))
      · apply connectOfLayerEdge
        · intro cAtom hcAtom
          rw [data.incidence.mem_cSkeletonEndpoints] at hcAtom
          rcases hcAtom with hcLower | hcUpper
          · have hcEq : cAtom = cAtom₁.1 := Subtype.ext
                (h.linePathWellFormed.eq_atom_of_edgeAtAtomOnSide
                  hcLower hfirstLower.1)
            rw [hcEq]
            exact cAtom₁.2
          · have hcEq : cAtom = cAtom₂.1 := Subtype.ext
                (h.linePathWellFormed.eq_atom_of_edgeAtAtomOnSide
                  hcUpper hsecondUpper.1)
            rw [hcEq]
            exact cAtom₂.2
        · exact Relation.EqvGen.trans _ _ _
            (Relation.EqvGen.symm _ _ hfirstLower.2) hsecondUpper.2
      · apply connectOfLayerEdge
        · intro cAtom hcAtom
          rw [data.incidence.mem_cSkeletonEndpoints] at hcAtom
          rcases hcAtom with hcLower | hcUpper
          · have hcEq : cAtom = cAtom₂.1 := Subtype.ext
                (h.linePathWellFormed.eq_atom_of_edgeAtAtomOnSide
                  hcLower hsecondLower.1)
            rw [hcEq]
            exact cAtom₂.2
          · have hcEq : cAtom = cAtom₁.1 := Subtype.ext
                (h.linePathWellFormed.eq_atom_of_edgeAtAtomOnSide
                  hcUpper hfirstUpper.1)
            rw [hcEq]
            exact cAtom₁.2
        · exact Relation.EqvGen.trans _ _ _
            (Relation.EqvGen.symm _ _ hsecondLower.2) hfirstUpper.2
      · exact False.elim (hEq (Subtype.ext (Subtype.ext
          (h.linePathWellFormed.eq_atom_of_edgeAtAtomOnSide
            hfirstUpper.1 hsecondUpper.1))))
  exact hcluster₁.symm.trans (hclusters.trans hcluster₂)

/-- Definition 3.11 inside one layer: an O-atom joins the clusters met by its
two distinct serial particle-line branches.  Coincident clusters are allowed,
so loops remain visible. -/
def LayerOAtomJoinsClusters (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    (atom : data.LayerOAtom layer)
    (first second : data.LayerCluster h layer) : Prop :=
  ∃ line₁ line₂ : data.incidence.Line,
    line₁ ≠ line₂ ∧
      data.LayerOLineBranchMeetsCluster h layer atom line₁ first ∧
      data.LayerOLineBranchMeetsCluster h layer atom line₂ second ∧
      ∀ line : data.incidence.Line,
        data.incidence.OLineBranch atom.1 line →
          line = line₁ ∨ line = line₂

/-- Joining clusters is symmetric in its endpoints. -/
theorem layerOAtomJoinsClusters_symm (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    (atom : data.LayerOAtom layer)
    {first second : data.LayerCluster h layer}
    (hjoins : data.LayerOAtomJoinsClusters h layer atom first second) :
    data.LayerOAtomJoinsClusters h layer atom second first := by
  rcases hjoins with ⟨line₁, line₂, hne, hfirst, hsecond, hall⟩
  refine ⟨line₂, line₁, hne.symm, hsecond, hfirst, ?_⟩
  intro line hline
  rcases hall line hline with hEq | hEq
  · exact Or.inr hEq
  · exact Or.inl hEq

/-- A layer O-atom has a unique unordered pair of cluster endpoints. -/
theorem layerOAtomJoinsClusters_pair_unique (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    (atom : data.LayerOAtom layer)
    {first second third fourth : data.LayerCluster h layer}
    (h₁₂ : data.LayerOAtomJoinsClusters h layer atom first second)
    (h₃₄ : data.LayerOAtomJoinsClusters h layer atom third fourth) :
    Sym2.mk first second = Sym2.mk third fourth := by
  rcases h₁₂ with
    ⟨line₁, line₂, hne₁₂, hbranch₁, hbranch₂, hall₁₂⟩
  rcases h₃₄ with
    ⟨line₃, line₄, hne₃₄, hbranch₃, hbranch₄, _⟩
  have hline₃ := hall₁₂ line₃ hbranch₃.toOLineBranch
  have hline₄ := hall₁₂ line₄ hbranch₄.toOLineBranch
  rcases hline₃ with h₃₁ | h₃₂
  · subst line₃
    rcases hline₄ with h₄₁ | h₄₂
    · exact False.elim (hne₃₄ h₄₁.symm)
    · subst line₄
      have hc₁₃ := data.layerOLineBranchMeetsCluster_unique
        h layer atom line₁ hbranch₁ hbranch₃
      have hc₂₄ := data.layerOLineBranchMeetsCluster_unique
        h layer atom line₂ hbranch₂ hbranch₄
      subst third
      subst fourth
      rfl
  · subst line₃
    rcases hline₄ with h₄₁ | h₄₂
    · subst line₄
      have hc₂₃ := data.layerOLineBranchMeetsCluster_unique
        h layer atom line₂ hbranch₂ hbranch₃
      have hc₁₄ := data.layerOLineBranchMeetsCluster_unique
        h layer atom line₁ hbranch₁ hbranch₄
      subst third
      subst fourth
      exact Sym2.eq_swap
    · exact False.elim (hne₃₄ h₄₂.symm)

/-- A layer O-atom contributes an edge to the auxiliary cluster graph exactly
when both of its branches meet retained layer clusters. -/
def IsLayerAuxiliaryClusterEdge (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    (atom : data.LayerOAtom layer) : Prop :=
  ∃ first second : data.LayerCluster h layer,
    data.LayerOAtomJoinsClusters h layer atom first second

/-- Every auxiliary layer edge has a unique unordered endpoint pair.  This
is the functionality premise needed to count each joining O-atom exactly
once in the cluster multigraph circuit rank. -/
theorem existsUnique_layerAuxiliaryClusterEndpoints (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    (atom : data.LayerOAtom layer)
    (hedge : data.IsLayerAuxiliaryClusterEdge h layer atom) :
    ∃! endpoints : Sym2 (data.LayerCluster h layer),
      ∃ first second : data.LayerCluster h layer,
        data.LayerOAtomJoinsClusters h layer atom first second ∧
          endpoints = Sym2.mk first second := by
  rcases hedge with ⟨first, second, hjoins⟩
  refine ⟨Sym2.mk first second,
    ⟨first, second, hjoins, rfl⟩, ?_⟩
  intro endpoints hendpoint
  rcases hendpoint with ⟨third, fourth, hjoins', rfl⟩
  exact data.layerOAtomJoinsClusters_pair_unique
    h layer atom hjoins' hjoins

/-- Edge identities of the auxiliary layer cluster multigraph. -/
def layerAuxiliaryClusterEdgeFinset (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds) :
    Finset (data.LayerOAtom layer) := by
  classical
  exact Finset.univ.filter fun atom =>
    data.IsLayerAuxiliaryClusterEdge h layer atom

/-- The literal edge carrier of the auxiliary layer cluster multigraph. -/
abbrev LayerAuxiliaryClusterEdge (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds) :=
  {atom : data.LayerOAtom layer //
    data.IsLayerAuxiliaryClusterEdge h layer atom}

noncomputable instance layerAuxiliaryClusterEdgeFintype
    (data : MoleculeData) (h : data.WellFormed)
    (layer : AtomLayer data.layers.bounds) :
    Fintype (data.LayerAuxiliaryClusterEdge h layer) :=
  Fintype.ofFinite _

/-- The unique unordered cluster endpoints of one joining O-atom. -/
def layerAuxiliaryClusterEndpoints (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    (edge : data.LayerAuxiliaryClusterEdge h layer) :
    Sym2 (data.LayerCluster h layer) :=
  Classical.choose
    (data.existsUnique_layerAuxiliaryClusterEndpoints h layer edge.1 edge.2)

/-- The selected endpoint pair has a joining presentation. -/
theorem layerAuxiliaryClusterEndpoints_spec (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    (edge : data.LayerAuxiliaryClusterEdge h layer) :
    ∃ first second : data.LayerCluster h layer,
      data.LayerOAtomJoinsClusters h layer edge.1 first second ∧
        data.layerAuxiliaryClusterEndpoints h layer edge =
          Sym2.mk first second :=
  (Classical.choose_spec
    (data.existsUnique_layerAuxiliaryClusterEndpoints
      h layer edge.1 edge.2)).1

/-- Exact endpoint specification for an auxiliary layer edge. -/
theorem layerAuxiliaryClusterEndpoints_eq_iff (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    (edge : data.LayerAuxiliaryClusterEdge h layer)
    (first second : data.LayerCluster h layer) :
    data.layerAuxiliaryClusterEndpoints h layer edge =
        Sym2.mk first second ↔
      data.LayerOAtomJoinsClusters h layer edge.1 first second := by
  rcases data.layerAuxiliaryClusterEndpoints_spec h layer edge with
    ⟨third, fourth, hjoins, hendpoints⟩
  constructor
  · intro hpair
    have hpairs : Sym2.mk third fourth = Sym2.mk first second :=
      hendpoints.symm.trans hpair
    rcases Sym2.eq_iff.mp hpairs with hsame | hswap
    · rcases hsame with ⟨rfl, rfl⟩
      exact hjoins
    · rcases hswap with ⟨rfl, rfl⟩
      exact data.layerOAtomJoinsClusters_symm h layer edge.1 hjoins
  · intro hjoins'
    exact hendpoints.trans
      (data.layerOAtomJoinsClusters_pair_unique
        h layer edge.1 hjoins hjoins')

/-- The finite undirected multigraph of clusters and joining O-atom edge
identities in one layer. -/
def layerAuxiliaryClusterMultigraph (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds) :
    FiniteUndirectedMultigraph
      (data.LayerCluster h layer) (data.LayerAuxiliaryClusterEdge h layer) where
  endpoints := data.layerAuxiliaryClusterEndpoints h layer

/-- Adjacency in the underlying auxiliary layer cluster multigraph. -/
def LayerClusterGraphAdjacent (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds) :=
  (data.layerAuxiliaryClusterMultigraph h layer).Adjacent

/-- Source-facing adjacency retains the joining O-atom witness. -/
theorem layerClusterGraphAdjacent_iff (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    (first second : data.LayerCluster h layer) :
    data.LayerClusterGraphAdjacent h layer first second ↔
      ∃ atom : data.LayerOAtom layer,
        data.LayerOAtomJoinsClusters h layer atom first second := by
  constructor
  · rintro ⟨edge, hconnects⟩
    exact ⟨edge.1,
      (data.layerAuxiliaryClusterEndpoints_eq_iff
        h layer edge first second).mp hconnects⟩
  · rintro ⟨atom, hjoins⟩
    let edge : data.LayerAuxiliaryClusterEdge h layer :=
      ⟨atom, ⟨first, second, hjoins⟩⟩
    exact ⟨edge, (data.layerAuxiliaryClusterEndpoints_eq_iff
      h layer edge first second).mpr hjoins⟩

/-- Auxiliary layer-cluster adjacency is symmetric. -/
theorem layerClusterGraphAdjacent_symm (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    {first second : data.LayerCluster h layer}
    (hadj : data.LayerClusterGraphAdjacent h layer first second) :
    data.LayerClusterGraphAdjacent h layer second first :=
  (data.layerAuxiliaryClusterMultigraph h layer).adjacent_symm hadj

/-- Connected components of the auxiliary layer cluster multigraph. -/
abbrev LayerClusterGraphComponent (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds) :=
  (data.layerAuxiliaryClusterMultigraph h layer).Component

/-- Integral circuit rank of the auxiliary cluster multigraph of `M_k`. -/
def layerClusterGraphCircuitRank (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds) : ℤ :=
  (data.layerAuxiliaryClusterMultigraph h layer).circuitRank

/-- Remark 3.14 for the auxiliary cluster multigraph. -/
theorem layerClusterGraphCircuitRank_nonneg (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds) :
    0 ≤ data.layerClusterGraphCircuitRank h layer :=
  (data.layerAuxiliaryClusterMultigraph h layer).circuitRank_nonneg

/-- Definition 3.20(1c): the auxiliary cluster multigraph of `M_k` is an
explicit edge-identity-preserving forest. -/
def LayerClusterGraphIsForest (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds) : Prop :=
  (data.layerAuxiliaryClusterMultigraph h layer).IsForest

/-- The source circuit-rank-zero formulation is equivalent to the explicit
rooted forest predicate. -/
theorem layerClusterGraphCircuitRank_eq_zero_iff_isForest
    (data : MoleculeData) (h : data.WellFormed)
    (layer : AtomLayer data.layers.bounds) :
    data.layerClusterGraphCircuitRank h layer = 0 ↔
      data.LayerClusterGraphIsForest h layer :=
  (data.layerAuxiliaryClusterMultigraph h layer).circuitRank_eq_zero_iff_isForest

/-- A line occurring in the bottom layer, used as a vertex of the initial
link graph. -/
abbrev BottomLayerLine (data : MoleculeData) :=
  {line : data.incidence.Line //
    line ∈ data.layers.linesOccurringAt data.layers.bounds.bottom}

/-- One initial-link identity joins the displayed bottom-layer lines. -/
def BottomInitialLinkJoins (data : MoleculeData) (h : data.WellFormed)
    (link : data.incidence.Link) (first second : data.BottomLayerLine) : Prop :=
  data.links.linkLines h.lineEndWellFormed link =
    Sym2.mk first.1 second.1

/-- A line incident to an initial link occurs in the bottom layer whenever
the molecule's lowest physical layer is `1`. -/
theorem line_mem_bottomLayer_of_initialLinkIncident_of_ellLo_eq_one
    (data : MoleculeData) (h : data.WellFormed)
    (hLo : data.layers.bounds.ellLo = 1)
    (link : data.incidence.Link) (line : data.incidence.Line)
    (hline : data.links.LineIncident h.lineEndWellFormed link line) :
    line ∈ data.layers.linesOccurringAt data.layers.bounds.bottom := by
  rw [data.layers.mem_linesOccurringAt]
  constructor
  · have hstart :=
      h.initialLinkWellFormed.startLayer_eq_one_of_lineIncident
        h.lineEndWellFormed hline
    change (data.layers.startLayer line).1 ≤ data.layers.bounds.ellLo
    omega
  · cases hfinish : data.layers.finishLayer line with
    | physical finish =>
        change data.layers.bounds.ellLo ≤ finish.1
        exact AtomLayer.lower_le finish
    | rootSentinel => trivial

/-- An initial-link identity contributes an edge to the graph on
`p(M_1)` exactly when both endpoints occur in the bottom layer. -/
def IsBottomInitialLinkEdge (data : MoleculeData) (h : data.WellFormed)
    (link : data.incidence.Link) : Prop :=
  ∃ first second : data.BottomLayerLine,
    data.BottomInitialLinkJoins h link first second

/-- Under the source condition `ellLo = 1`, every initial-link identity has
both endpoints in `p(M_1)` and therefore contributes to the bottom graph. -/
theorem isBottomInitialLinkEdge_of_ellLo_eq_one
    (data : MoleculeData) (h : data.WellFormed)
    (hLo : data.layers.bounds.ellLo = 1)
    (link : data.incidence.Link) :
    data.IsBottomInitialLinkEdge h link := by
  change ∃ first second : data.BottomLayerLine,
    data.links.linkLines h.lineEndWellFormed link =
      Sym2.mk first.1 second.1
  generalize hp : data.links.linkLines h.lineEndWellFormed link = pair
  induction pair using Sym2.inductionOn with
  | _ firstLine secondLine =>
      have hfirstIncident :
          data.links.LineIncident h.lineEndWellFormed link firstLine := by
        unfold InitialLinkData.LineIncident
        rw [hp]
        simp
      have hsecondIncident :
          data.links.LineIncident h.lineEndWellFormed link secondLine := by
        unfold InitialLinkData.LineIncident
        rw [hp]
        simp
      let first : data.BottomLayerLine :=
        ⟨firstLine,
          data.line_mem_bottomLayer_of_initialLinkIncident_of_ellLo_eq_one
            h hLo link firstLine hfirstIncident⟩
      let second : data.BottomLayerLine :=
        ⟨secondLine,
          data.line_mem_bottomLayer_of_initialLinkIncident_of_ellLo_eq_one
            h hLo link secondLine hsecondIncident⟩
      exact ⟨first, second, rfl⟩

/-- Initial-link edge identities on `p(M_1)`. -/
def bottomInitialLinkEdgeFinset (data : MoleculeData)
    (h : data.WellFormed) : Finset data.incidence.Link := by
  classical
  exact data.incidence.linkFinset.filter fun link =>
    data.IsBottomInitialLinkEdge h link

/-- With lowest layer `1`, the bottom initial-link edge finset is the complete
initial-link identity finset. -/
theorem bottomInitialLinkEdgeFinset_eq_linkFinset_of_ellLo_eq_one
    (data : MoleculeData) (h : data.WellFormed)
    (hLo : data.layers.bounds.ellLo = 1) :
    data.bottomInitialLinkEdgeFinset h = data.incidence.linkFinset := by
  ext link
  simp [bottomInitialLinkEdgeFinset,
    data.isBottomInitialLinkEdge_of_ellLo_eq_one h hLo link]

/-- A fixed initial-link identity has a unique unordered pair of
bottom-layer endpoints. -/
theorem bottomInitialLinkJoins_pair_unique (data : MoleculeData)
    (h : data.WellFormed) (link : data.incidence.Link)
    {first second third fourth : data.BottomLayerLine}
    (h₁₂ : data.BottomInitialLinkJoins h link first second)
    (h₃₄ : data.BottomInitialLinkJoins h link third fourth) :
    Sym2.mk first second = Sym2.mk third fourth := by
  have hpairs : Sym2.mk first.1 second.1 = Sym2.mk third.1 fourth.1 :=
    h₁₂.symm.trans h₃₄
  rcases Sym2.eq_iff.mp hpairs with hsame | hswap
  · exact Sym2.eq_iff.mpr (Or.inl
      ⟨Subtype.ext hsame.1, Subtype.ext hsame.2⟩)
  · exact Sym2.eq_iff.mpr (Or.inr
      ⟨Subtype.ext hswap.1, Subtype.ext hswap.2⟩)

/-- Every bottom initial-link edge has a unique unordered endpoint pair. -/
theorem existsUnique_bottomInitialLinkEndpoints (data : MoleculeData)
    (h : data.WellFormed) (link : data.incidence.Link)
    (hedge : data.IsBottomInitialLinkEdge h link) :
    ∃! endpoints : Sym2 data.BottomLayerLine,
      ∃ first second : data.BottomLayerLine,
        data.BottomInitialLinkJoins h link first second ∧
          endpoints = Sym2.mk first second := by
  rcases hedge with ⟨first, second, hjoins⟩
  refine ⟨Sym2.mk first second, ⟨first, second, hjoins, rfl⟩, ?_⟩
  intro endpoints hendpoint
  rcases hendpoint with ⟨third, fourth, hjoins', rfl⟩
  exact data.bottomInitialLinkJoins_pair_unique h link hjoins' hjoins

/-- The literal edge carrier of the bottom initial-link multigraph. -/
abbrev BottomInitialLinkEdge (data : MoleculeData) (h : data.WellFormed) :=
  {link : data.incidence.Link // data.IsBottomInitialLinkEdge h link}

noncomputable instance bottomInitialLinkEdgeFintype
    (data : MoleculeData) (h : data.WellFormed) :
    Fintype (data.BottomInitialLinkEdge h) :=
  Fintype.ofFinite _

/-- The unique unordered bottom-layer endpoints of one initial-link edge. -/
def bottomInitialLinkEndpoints (data : MoleculeData)
    (h : data.WellFormed) (edge : data.BottomInitialLinkEdge h) :
    Sym2 data.BottomLayerLine :=
  Classical.choose
    (data.existsUnique_bottomInitialLinkEndpoints h edge.1 edge.2)

theorem bottomInitialLinkEndpoints_spec (data : MoleculeData)
    (h : data.WellFormed) (edge : data.BottomInitialLinkEdge h) :
    ∃ first second : data.BottomLayerLine,
      data.BottomInitialLinkJoins h edge.1 first second ∧
        data.bottomInitialLinkEndpoints h edge = Sym2.mk first second :=
  (Classical.choose_spec
    (data.existsUnique_bottomInitialLinkEndpoints h edge.1 edge.2)).1

theorem bottomInitialLinkEndpoints_eq_iff (data : MoleculeData)
    (h : data.WellFormed) (edge : data.BottomInitialLinkEdge h)
    (first second : data.BottomLayerLine) :
    data.bottomInitialLinkEndpoints h edge = Sym2.mk first second ↔
      data.BottomInitialLinkJoins h edge.1 first second := by
  rcases data.bottomInitialLinkEndpoints_spec h edge with
    ⟨third, fourth, hjoins, hendpoints⟩
  constructor
  · intro hpair
    have hpairs : Sym2.mk third fourth = Sym2.mk first second :=
      hendpoints.symm.trans hpair
    rcases Sym2.eq_iff.mp hpairs with hsame | hswap
    · rcases hsame with ⟨rfl, rfl⟩
      exact hjoins
    · rcases hswap with ⟨rfl, rfl⟩
      exact hjoins.trans Sym2.eq_swap
  · intro hjoins'
    exact hendpoints.trans
      (data.bottomInitialLinkJoins_pair_unique h edge.1 hjoins hjoins')

/-- The finite undirected multigraph on `p(M_1)` with literal initial-link
identities as edges. -/
def bottomInitialLinkMultigraph (data : MoleculeData)
    (h : data.WellFormed) :
    FiniteUndirectedMultigraph data.BottomLayerLine
      (data.BottomInitialLinkEdge h) where
  endpoints := data.bottomInitialLinkEndpoints h

/-- Adjacency in the initial-link multigraph. -/
def BottomInitialLinkAdjacent (data : MoleculeData) (h : data.WellFormed) :=
  (data.bottomInitialLinkMultigraph h).Adjacent

/-- Source-facing initial-link adjacency retains the link identity witness. -/
theorem bottomInitialLinkAdjacent_iff (data : MoleculeData)
    (h : data.WellFormed) (first second : data.BottomLayerLine) :
    data.BottomInitialLinkAdjacent h first second ↔
      ∃ link : data.incidence.Link,
        data.BottomInitialLinkJoins h link first second := by
  constructor
  · rintro ⟨edge, hconnects⟩
    exact ⟨edge.1,
      (data.bottomInitialLinkEndpoints_eq_iff
        h edge first second).mp hconnects⟩
  · rintro ⟨link, hjoins⟩
    let edge : data.BottomInitialLinkEdge h :=
      ⟨link, ⟨first, second, hjoins⟩⟩
    exact ⟨edge, (data.bottomInitialLinkEndpoints_eq_iff
      h edge first second).mpr hjoins⟩

/-- Initial-link adjacency is symmetric. -/
theorem bottomInitialLinkAdjacent_symm (data : MoleculeData)
    (h : data.WellFormed) {first second : data.BottomLayerLine}
    (hadj : data.BottomInitialLinkAdjacent h first second) :
    data.BottomInitialLinkAdjacent h second first := by
  exact (data.bottomInitialLinkMultigraph h).adjacent_symm hadj

/-- Connected components of the initial-link graph. -/
abbrev BottomInitialLinkComponent (data : MoleculeData)
    (h : data.WellFormed) :=
  (data.bottomInitialLinkMultigraph h).Component

/-- Integral circuit rank of the initial-link multigraph on `p(M_1)`. -/
def bottomInitialLinkCircuitRank (data : MoleculeData)
    (h : data.WellFormed) : ℤ :=
  (data.bottomInitialLinkMultigraph h).circuitRank

/-- Cardinal form of the bottom initial-link circuit rank. -/
theorem bottomInitialLinkCircuitRank_eq_card_formula (data : MoleculeData)
    (h : data.WellFormed) :
    data.bottomInitialLinkCircuitRank h =
      ((data.bottomInitialLinkEdgeFinset h).card : ℤ) -
        ((data.layers.linesOccurringAt data.layers.bounds.bottom).card : ℤ) +
          (Fintype.card (data.BottomInitialLinkComponent h) : ℤ) := by
  unfold bottomInitialLinkCircuitRank FiniteUndirectedMultigraph.circuitRank
  rw [Fintype.card_of_subtype (data.bottomInitialLinkEdgeFinset h) (by
      intro link
      simp [bottomInitialLinkEdgeFinset]),
    Fintype.card_of_subtype
      (data.layers.linesOccurringAt data.layers.bounds.bottom) (by simp)]

/-- Definition 3.20(1c)'s explicit edge-identity-preserving initial-link
forest condition. -/
def BottomInitialLinkGraphIsForest (data : MoleculeData)
    (h : data.WellFormed) : Prop :=
  (data.bottomInitialLinkMultigraph h).IsForest

theorem bottomInitialLinkCircuitRank_eq_zero_iff_isForest
    (data : MoleculeData) (h : data.WellFormed) :
    data.bottomInitialLinkCircuitRank h = 0 ↔
      data.BottomInitialLinkGraphIsForest h :=
  (data.bottomInitialLinkMultigraph h).circuitRank_eq_zero_iff_isForest

theorem bottomInitialLinkCircuitRank_nonneg
    (data : MoleculeData) (h : data.WellFormed) :
    0 ≤ data.bottomInitialLinkCircuitRank h :=
  (data.bottomInitialLinkMultigraph h).circuitRank_nonneg

/-! ## The four source clauses -/

/-- Numerical inputs to the multi-layer sets in Definition 3.20. -/
structure Definition320Parameters where
  ell : ℕ
  ell_positive : 1 ≤ ell
  L : ℕ
  ell_le_L : ell ≤ L
  particleCap : ℕ → ℕ
  clusterCap : ℕ → ℕ
  recollisionCap : ℕ

/-- Definition 3.20(1a) at one layer, excluding the global lowest/highest
layer equalities. -/
def Definition320ClauseAAt (parameters : Definition320Parameters)
    (data : MoleculeData) (h : data.WellFormed)
    (layer : AtomLayer data.layers.bounds) : Prop :=
  (data.layers.linesCrossingAt layer).card ≤
      parameters.particleCap layer.1 ∧
    (∀ component : data.LayerComponent layer,
      data.layerComponentClusterNumber h layer component <
        parameters.clusterCap layer.1) ∧
    ∀ cluster : data.LayerCluster h layer,
      data.layerClusterParticleNumber h layer cluster ≤
          parameters.clusterCap layer.1 ∧
        data.layerClusterRecollisionNumber h layer cluster ≤
          (parameters.recollisionCap : ℤ)

/-- Definition 3.20(1b) at one layer. -/
def Definition320ClauseBAt (data : MoleculeData) (_h : data.WellFormed)
    (layer : AtomLayer data.layers.bounds) : Prop :=
  (∀ line ∈ data.layers.linesOccurringAt layer,
      (∃ rootLine ∈ data.layers.linesCrossingAt layer,
        data.incidence.LinesConnectedVia (data.layers.atomsAt layer)
          line rootLine) ∨
        line ∈ data.layers.linesCrossingAt layer) ∧
    ∀ component : data.LayerComponent layer,
      ∃ rootLine ∈ data.layers.linesCrossingAt layer,
        data.LineMeetsLayerComponent layer component rootLine

/-- The first alternative in Definition 3.20(1d): connection to another
root line in the same layer. -/
def ConnectedToAnotherCrossingLine (data : MoleculeData)
    (layer : AtomLayer data.layers.bounds) (line : data.incidence.Line) :
    Prop :=
  ∃ other ∈ data.layers.linesCrossingAt layer,
    other ≠ line ∧
      data.incidence.LinesConnectedVia (data.layers.atomsAt layer)
        line other

/-- Definition 3.20(1d) at the bottom layer, where `r(M_0)` is replaced by
the particle lines involved in initial links. -/
def Definition320ClauseDBottom (data : MoleculeData)
    (h : data.WellFormed) : Prop :=
  ∀ line ∈ data.layers.linesCrossingAt data.layers.bounds.bottom,
    data.ConnectedToAnotherCrossingLine data.layers.bounds.bottom line ∨
      (∃ linkedLine : data.incidence.Line,
        data.LineHasInitialLink h linkedLine ∧
          data.incidence.LinesConnectedVia
            (data.layers.atomsAt data.layers.bounds.bottom) line linkedLine) ∨
      data.LineHasInitialLink h line

/-- Definition 3.20(1d) at a non-bottom layer, with an explicit predecessor
physical layer. -/
def Definition320ClauseDAbove (data : MoleculeData)
    (layer previous : AtomLayer data.layers.bounds) : Prop :=
  previous.1 + 1 = layer.1 ∧
    ∀ line ∈ data.layers.linesCrossingAt layer,
      data.ConnectedToAnotherCrossingLine layer line ∨
        (∃ previousLine ∈ data.layers.linesCrossingAt previous,
          data.incidence.LinesConnectedVia (data.layers.atomsAt layer)
            line previousLine) ∨
        line ∈ data.layers.linesCrossingAt previous

/-- Definition 3.20(1d), including its special `ell' = 1` convention. -/
def Definition320ClauseDAt (data : MoleculeData) (h : data.WellFormed)
    (layer : AtomLayer data.layers.bounds) : Prop :=
  if layer = data.layers.bounds.bottom then
    data.Definition320ClauseDBottom h
  else
    ∃ previous : AtomLayer data.layers.bounds,
      data.Definition320ClauseDAbove layer previous

/-- Definition 3.20(1c), with the layer cluster graph and the single initial
link graph kept as its two separate conjuncts. -/
def Definition320ClauseC (data : MoleculeData) (h : data.WellFormed) : Prop :=
  (∀ layer : AtomLayer data.layers.bounds,
    data.LayerClusterGraphIsForest h layer) ∧
  data.BottomInitialLinkGraphIsForest h

/-- Exact representative predicate for `F_Lambda_ell`, Definition 3.20(1). -/
def IsFRepresentative (parameters : Definition320Parameters)
    (M : LabeledMolecule) : Prop :=
  M.data.layers.bounds.ellLo = 1 ∧
    M.data.layers.bounds.ellHi = parameters.ell ∧
    (∀ layer : AtomLayer M.data.layers.bounds,
      Definition320ClauseAAt parameters M.data M.wellFormed layer) ∧
    (∀ layer : AtomLayer M.data.layers.bounds,
      M.data.Definition320ClauseBAt M.wellFormed layer) ∧
    M.data.Definition320ClauseC M.wellFormed ∧
    ∀ layer : AtomLayer M.data.layers.bounds,
      M.data.Definition320ClauseDAt M.wellFormed layer

/-- Definition 3.20(2)'s replacement for (1a) in the highest layer. -/
def Definition320TopErrorClauseA (parameters : Definition320Parameters)
    (data : MoleculeData) (h : data.WellFormed) : Prop :=
  (∀ component : data.LayerComponent data.layers.bounds.top,
    data.layerComponentClusterNumber h data.layers.bounds.top component ≤
      parameters.clusterCap parameters.ell) ∧
  ∃! component : data.LayerComponent data.layers.bounds.top,
    data.layerComponentClusterNumber h data.layers.bounds.top component =
      parameters.clusterCap parameters.ell

/-- Exact representative predicate for `F_Lambda_ell^err`, Definition
3.20(2).  Clause (1d) is omitted only at the highest layer, and the complete
top-layer instance of (1a) is replaced by the printed error clause. -/
def IsFErrorRepresentative (parameters : Definition320Parameters)
    (M : LabeledMolecule) : Prop :=
  M.data.layers.bounds.ellLo = 1 ∧
    M.data.layers.bounds.ellHi = parameters.ell ∧
    (∀ layer : AtomLayer M.data.layers.bounds,
      layer.1 < parameters.ell →
        Definition320ClauseAAt parameters M.data M.wellFormed layer) ∧
    Definition320TopErrorClauseA parameters M.data M.wellFormed ∧
    (∀ layer : AtomLayer M.data.layers.bounds,
      M.data.Definition320ClauseBAt M.wellFormed layer) ∧
    M.data.Definition320ClauseC M.wellFormed ∧
    ∀ layer : AtomLayer M.data.layers.bounds,
      layer.1 < parameters.ell →
        M.data.Definition320ClauseDAt M.wellFormed layer

/-- The single-layer inputs to `T_Lambda_ell` in Definition 3.20(3). -/
structure Definition320TParameters where
  ell : ℕ
  ell_positive : 1 ≤ ell
  L : ℕ
  ell_le_L : ell ≤ L
  particleCap : ℕ
  particleCap_positive : 1 ≤ particleCap
  clusterCap : ℕ
  recollisionCap : ℕ

/-- Clause (1a) for the single-layer set T.  The globally fixed paper value
`A_ell` is retained explicitly as `particleCap`, even though the subsequent
unique-root clause and `particleCap_positive` make this first inequality
automatic for representatives. -/
def Definition320TClauseA (parameters : Definition320TParameters)
    (data : MoleculeData) (h : data.WellFormed) : Prop :=
  (data.layers.linesCrossingAt data.layers.bounds.top).card ≤
      parameters.particleCap ∧
  (∀ component : data.LayerComponent data.layers.bounds.top,
    data.layerComponentClusterNumber h data.layers.bounds.top component <
      parameters.clusterCap) ∧
  ∀ cluster : data.LayerCluster h data.layers.bounds.top,
    data.layerClusterParticleNumber h data.layers.bounds.top cluster ≤
        parameters.clusterCap ∧
      data.layerClusterRecollisionNumber h data.layers.bounds.top cluster ≤
        (parameters.recollisionCap : ℤ)

/-- Definition 3.20(3): there is exactly one root particle line and it has
label `1`. -/
def HasUniqueRootLabeledOne (M : LabeledMolecule) : Prop :=
  (∃! line : M.data.incidence.Line,
    M.data.layers.IsRootLine line) ∧
  ∀ line, M.data.layers.IsRootLine line → M.labels line = 1

/-- A unique molecule root is exactly one crossing line in the sole top
layer. -/
theorem HasUniqueRootLabeledOne.topLayerCrossingCard_eq_one
    {M : LabeledMolecule} (hroot : HasUniqueRootLabeledOne M) :
    (M.data.layers.linesCrossingAt M.data.layers.bounds.top).card = 1 := by
  rw [M.data.layers.linesCrossingAt_top_eq_rootLines, Finset.card_eq_one]
  rcases hroot.1 with ⟨root, hrootLine, hunique⟩
  refine ⟨root, (Finset.eq_singleton_iff_unique_mem).mpr ⟨?_, ?_⟩⟩
  · exact (M.data.layers.mem_rootLines root).mpr hrootLine
  · intro line hline
    exact hunique line ((M.data.layers.mem_rootLines line).mp hline)

/-- The `A_ell` part of clause (1a) follows from the unique-root condition
and the paper-domain positivity of `A_ell`. -/
theorem HasUniqueRootLabeledOne.topLayerCrossingCard_le_particleCap
    {M : LabeledMolecule} (parameters : Definition320TParameters)
    (hroot : HasUniqueRootLabeledOne M) :
    (M.data.layers.linesCrossingAt M.data.layers.bounds.top).card ≤
      parameters.particleCap := by
  rw [hroot.topLayerCrossingCard_eq_one]
  exact parameters.particleCap_positive

/-- Exact representative predicate for `T_Lambda_ell`, Definition 3.20(3). -/
def IsTRepresentative (parameters : Definition320TParameters)
    (M : LabeledMolecule) : Prop :=
  M.data.layers.bounds.ellLo = parameters.ell ∧
    M.data.layers.bounds.ellHi = parameters.ell ∧
    M.data.incidence.linkCount = 0 ∧
    HasUniqueRootLabeledOne M ∧
    Definition320TClauseA parameters M.data M.wellFormed ∧
    M.data.Definition320ClauseBAt M.wellFormed M.data.layers.bounds.top ∧
    M.data.LayerClusterGraphIsForest M.wellFormed
      M.data.layers.bounds.top ∧
    M.data.BottomInitialLinkGraphIsForest M.wellFormed

/-- The induced-layer empty-line convention: an occurring particle line is
an empty end of `M_k` exactly when it meets no atom of `M_k`.  This names the
boundary convention explicitly without claiming an incidence-level cutting
construction. -/
def IsInducedEmptyLineAt (data : MoleculeData)
    (layer : AtomLayer data.layers.bounds)
    (line : data.incidence.Line) : Prop :=
  line ∈ data.layers.linesOccurringAt layer ∧
    ¬ data.incidence.LineIntersectsAtomSet
      (data.layers.atomsAt layer) line

/-- Characterization of the induced empty-line convention. -/
theorem isInducedEmptyLineAt_iff (data : MoleculeData)
    (layer : AtomLayer data.layers.bounds)
    (line : data.incidence.Line) :
    data.IsInducedEmptyLineAt layer line ↔
      line ∈ data.layers.linesOccurringAt layer ∧
        ¬ data.incidence.LineIntersectsAtomSet
          (data.layers.atomsAt layer) line :=
  Iff.rfl

/-- Definition 3.20(4)'s statement that the atom-bearing part of the top
layer is connected, while every induced empty line there is a root particle
line. -/
def TopLayerConnectedApartFromEmptyRootLines (data : MoleculeData) : Prop :=
  data.incidence.bondComponentNumber
      (data.layers.atomsAt data.layers.bounds.top) ≤ 1 ∧
    ∀ line : data.incidence.Line,
      data.IsInducedEmptyLineAt data.layers.bounds.top line →
      data.layers.IsRootLine line

/-- Definition 3.20(4)'s exceptional highest-layer conditions. -/
def Definition320TruncationTopClause
    (parameters : Definition320Parameters) (data : MoleculeData)
    (h : data.WellFormed) : Prop :=
  data.TopLayerConnectedApartFromEmptyRootLines ∧
    data.incidence.IsCAtomSet
      (data.layers.atomsAt data.layers.bounds.top) ∧
    (data.layers.linesOccurringAt data.layers.bounds.top).card ≤
      3 * parameters.clusterCap parameters.ell ∧
    data.incidence.recollisionNumber h.bondOrientation
        (data.layers.atomsAt data.layers.bounds.top) ≤
      (2 * parameters.recollisionCap : ℕ) ∧
    ((data.layers.linesOccurringAt data.layers.bounds.top).card >
        parameters.clusterCap parameters.ell ∨
      data.incidence.recollisionNumber h.bondOrientation
          (data.layers.atomsAt data.layers.bounds.top) >
        (parameters.recollisionCap : ℤ))

/-- Exact representative predicate for `F_Lambda_ell^trc.err`, Definition
3.20(4). -/
def IsFTruncationErrorRepresentative
    (parameters : Definition320Parameters) (M : LabeledMolecule) : Prop :=
  M.data.layers.bounds.ellLo = 1 ∧
    M.data.layers.bounds.ellHi = parameters.ell ∧
    (∀ layer : AtomLayer M.data.layers.bounds,
      layer.1 < parameters.ell →
        Definition320ClauseAAt parameters M.data M.wellFormed layer) ∧
    (∀ layer : AtomLayer M.data.layers.bounds,
      layer.1 < parameters.ell →
        M.data.Definition320ClauseBAt M.wellFormed layer) ∧
    (∀ layer : AtomLayer M.data.layers.bounds,
      layer.1 < parameters.ell →
        M.data.LayerClusterGraphIsForest M.wellFormed layer) ∧
    M.data.BottomInitialLinkGraphIsForest M.wellFormed ∧
    (∀ layer : AtomLayer M.data.layers.bounds,
      layer.1 < parameters.ell →
        M.data.Definition320ClauseDAt M.wellFormed layer) ∧
    Definition320TruncationTopClause parameters M.data M.wellFormed

end MoleculeData

/-! ## Quotient sets of representatives -/

/-- Restrict Definition 3.3 equivalence to representatives satisfying a
specified structural predicate. -/
def representativeSetoid (predicate : LabeledMolecule → Prop) :
    Setoid {M : LabeledMolecule // predicate M} where
  r := fun first second => LabeledMoleculeEquivalent first.1 second.1
  iseqv := ⟨fun M => ⟨LabeledMoleculeIso.refl M.1⟩,
    fun ⟨iso⟩ => ⟨iso.symm⟩,
    fun ⟨left⟩ ⟨right⟩ => ⟨left.trans right⟩⟩

/-- The set `F_Lambda_ell` of Definition 3.20(1), represented as a type of
equivalence classes. -/
abbrev Definition320F (parameters : MoleculeData.Definition320Parameters) :=
  Quotient (representativeSetoid
    (MoleculeData.IsFRepresentative parameters))

/-- The set `F_Lambda_ell^err` of Definition 3.20(2). -/
abbrev Definition320FError
    (parameters : MoleculeData.Definition320Parameters) :=
  Quotient (representativeSetoid
    (MoleculeData.IsFErrorRepresentative parameters))

/-- The set `T_Lambda_ell` of Definition 3.20(3). -/
abbrev Definition320T
    (parameters : MoleculeData.Definition320TParameters) :=
  Quotient (representativeSetoid
    (MoleculeData.IsTRepresentative parameters))

/-- The set `F_Lambda_ell^trc.err` of Definition 3.20(4). -/
abbrev Definition320FTruncationError
    (parameters : MoleculeData.Definition320Parameters) :=
  Quotient (representativeSetoid
    (MoleculeData.IsFTruncationErrorRepresentative parameters))

end

end Boltzmann.Molecule
