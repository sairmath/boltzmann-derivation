module

public import Boltzmann.Combinatorics.FiniteMultigraph
public import Boltzmann.Molecule.DeletedClusters

/-!
# The intrinsic auxiliary graph on all-O-deleted clusters

Paper Definition 3.11 associates an auxiliary multigraph to a molecule after
all O-atoms have been deleted.  Its vertices are the resulting clusters and
its edge identities are the original O-atoms.  The two serial particle-line
branches through an O-atom determine its unordered pair of endpoint
clusters.  Coincident endpoint clusters are retained as loops.

This file uses raw edge quotients for the cluster carrier.  Consequently a
branch with no retained C-atom still has an owner: after deletion it is an
empty-end cluster represented by either raw edge on that serial branch.  The
two bottom ports of an atom give an intrinsic unordered presentation of its
two branches.  Although a classical representative is selected below, the
endpoint-independence theorem proves that its ordering and identities do not
affect the resulting unordered pair.
-/

@[expose] public section

namespace Boltzmann.Molecule

open Boltzmann.Combinatorics

namespace RawIncidence

noncomputable section

/-! ## The two intrinsic branch ports -/

/-- An unordered presentation of the two bottom ports at one atom.

The equality field is exhaustive, so this is not additional molecule data.
Swapping the two fields gives the same branch pair. -/
structure BottomPortPair (M : RawIncidence) (atom : M.Atom) where
  first : M.Port
  second : M.Port
  first_ne_second : first ≠ second
  exact_ports : M.bottomPortsAt atom = {first, second}

/-- Atomic bottom valence supplies a presentation of the two branch ports. -/
theorem exists_bottomPortPair (M : RawIncidence)
    (hbottom : M.AtomsHaveTwoBottomPorts) (atom : M.Atom) :
    Nonempty (M.BottomPortPair atom) := by
  rcases Finset.card_eq_two.mp (hbottom atom) with
    ⟨first, second, hne, hexact⟩
  exact ⟨⟨first, second, hne, hexact⟩⟩

/-- A fixed presentation of the two bottom ports.  All graph-level results
below are invariant under this classical choice. -/
def bottomPortPair (M : RawIncidence)
    (hbottom : M.AtomsHaveTwoBottomPorts) (atom : M.Atom) :
    M.BottomPortPair atom :=
  Classical.choice (M.exists_bottomPortPair hbottom atom)

namespace BottomPortPair

@[simp]
theorem first_mem {M : RawIncidence} {atom : M.Atom}
    (pair : M.BottomPortPair atom) :
    pair.first ∈ M.bottomPortsAt atom := by
  rw [pair.exact_ports]
  simp

@[simp]
theorem second_mem {M : RawIncidence} {atom : M.Atom}
    (pair : M.BottomPortPair atom) :
    pair.second ∈ M.bottomPortsAt atom := by
  rw [pair.exact_ports]
  simp

/-- Every bottom port is one of the two displayed branch ports. -/
theorem eq_first_or_eq_second {M : RawIncidence} {atom : M.Atom}
    (pair : M.BottomPortPair atom) {port : M.Port}
    (hport : port ∈ M.bottomPortsAt atom) :
    port = pair.first ∨ port = pair.second := by
  rw [pair.exact_ports] at hport
  simpa using hport

/-- Two exhaustive presentations determine the same unordered port pair. -/
theorem sym2_eq {M : RawIncidence} {atom : M.Atom}
    (first second : M.BottomPortPair atom) :
    Sym2.mk first.first first.second =
      Sym2.mk second.first second.second := by
  have hfirst := second.eq_first_or_eq_second first.first_mem
  have hsecond := second.eq_first_or_eq_second first.second_mem
  rcases hfirst with h11 | h12
  · rcases hsecond with h21 | h22
    · exact False.elim (first.first_ne_second (h11.trans h21.symm))
    · exact (Sym2.eq_iff.mpr (Or.inl ⟨h11, h22⟩))
  · rcases hsecond with h21 | h22
    · exact (Sym2.eq_iff.mpr (Or.inr ⟨h12, h21⟩))
    · exact False.elim (first.first_ne_second (h12.trans h22.symm))

end BottomPortPair

/-! ## Serial branches and their deleted-cluster owners -/

/-- A bottom port determines a bottom edge incident to its atom. -/
theorem edgeAtAtomOnBottom_portEdge {M : RawIncidence}
    {atom : M.Atom} {port : M.Port}
    (hport : port ∈ M.bottomPortsAt atom) :
    M.EdgeAtAtomOnSide atom .bottom (M.portEdge port) := by
  rw [M.edgeAtAtomOnSide_iff]
  exact ⟨port, (M.mem_bottomPortsAt atom port).mp hport |>.1,
    (M.mem_bottomPortsAt atom port).mp hport |>.2, rfl⟩

/-- Two ports on the same side of one well-formed edge are equal. -/
theorem LinePathWellFormed.eq_port_of_same_edge_on_side
    {M : RawIncidence} (hpath : M.LinePathWellFormed)
    {first second : M.Port} {side : Side}
    (hedge : M.portEdge first = M.portEdge second)
    (hfirst : M.portSide first = side)
    (hsecond : M.portSide second = side) :
    first = second := by
  let edge := M.portEdge first
  have hfirstMem : first ∈ M.portsOfEdgeOnSide edge side := by
    rw [M.mem_portsOfEdgeOnSide]
    exact ⟨rfl, hfirst⟩
  have hsecondMem : second ∈ M.portsOfEdgeOnSide edge side := by
    rw [M.mem_portsOfEdgeOnSide]
    exact ⟨hedge.symm, hsecond⟩
  cases hform : M.edgeForm edge with
  | bond =>
      have hcard : (M.portsOfEdgeOnSide edge side).card = 1 := by
        cases side with
        | bottom => exact hpath.bondOrientation.bottomPort_card edge hform
        | top => exact hpath.bondOrientation.topPort_card edge hform
      exact (Finset.card_eq_one_iff_existsUnique.mp hcard).unique
        hfirstMem hsecondMem
  | nonemptyEnd status =>
      have hcard : (M.portsOfEdge edge).card = 1 :=
        hpath.nonemptyEndArity edge status hform
      apply (Finset.card_eq_one_iff_existsUnique.mp hcard).unique
      · exact (M.mem_portsOfEdge edge first).mpr rfl
      · exact (M.mem_portsOfEdge edge second).mpr hedge.symm
  | emptyEnd =>
      have hempty := M.portsOfEdge_eq_empty_of_emptyEnd
        hpath.emptyEndArity hform
      have : first ∈ M.portsOfEdge edge :=
        (M.mem_portsOfEdge edge first).mpr rfl
      rw [hempty] at this
      simp at this

/-- Every bottom port at an atom is the incoming edge of a serial branch
through that atom.  Empty particle lines are excluded automatically because
their unique edge has no port. -/
theorem LinePathWellFormed.exists_serialAt_portEdge
    {M : RawIncidence} (hpath : M.LinePathWellFormed)
    {atom : M.Atom} {port : M.Port}
    (hport : port ∈ M.bottomPortsAt atom) :
    ∃ upper : M.Edge,
      M.SerialAt atom (M.portEdge port) upper := by
  let lower := M.portEdge port
  let line := M.lineOfEdge lower
  have hlowerIncidence : M.EdgeAtAtomOnSide atom .bottom lower :=
    edgeAtAtomOnBottom_portEdge hport
  have hlowerOwner : M.lineOfEdge lower = line := rfl
  have hlowerMem : lower ∈ M.edgesOfLine line :=
    (M.mem_edgesOfLine line lower).mpr hlowerOwner
  have hbottomNonempty :
      M.edgeForm (hpath.lineEnds.bottomEndOf line).1 ≠ .emptyEnd := by
    intro hempty
    have hedgeEq : lower = (hpath.lineEnds.bottomEndOf line).1 := by
      rw [hpath.edgesOfLine_eq_singleton_of_bottom_emptyEnd line hempty]
        at hlowerMem
      simpa using hlowerMem
    exact hpath.not_edgeAtAtomOnSide_of_emptyEnd hempty atom .bottom
      (hedgeEq ▸ hlowerIncidence)
  rcases hpath.exists_traversal_of_bottom_not_emptyEnd line hbottomNonempty with
    ⟨htopNonempty, start, walk, _hnodupEdges, _hnodupAtoms, hedges⟩
  have hlowerWalk : lower ∈ walk.edges := by
    have : lower ∈ walk.edges.toFinset := by
      rw [hedges, M.mem_edgesOfLine]
    simpa using this
  rcases hpath.exists_transition_or_eq_top_of_bottom_incidence walk
      hlowerWalk hlowerIncidence with htransition | hlowerTop
  · rcases htransition with ⟨upper, hmem⟩
    exact ⟨upper, walk.serialAt_of_mem_transitions hmem⟩
  ·
    exact False.elim
      (hpath.not_edgeAtAtomOnSide_bottom_of_topEnd
        (hpath.lineEnds.topEndOf line).2 htopNonempty atom
        (hlowerTop ▸ hlowerIncidence))

/-- The two bottom ports at an atom belong to distinct particle lines. -/
theorem BottomPortPair.lineOfPortEdge_ne
    {M : RawIncidence} (hpath : M.LinePathWellFormed)
    {atom : M.Atom} (pair : M.BottomPortPair atom) :
    M.lineOfEdge (M.portEdge pair.first) ≠
      M.lineOfEdge (M.portEdge pair.second) := by
  rcases hpath.exists_serialAt_portEdge pair.first_mem with
    ⟨firstUpper, hfirstSerial⟩
  rcases hpath.exists_serialAt_portEdge pair.second_mem with
    ⟨secondUpper, hsecondSerial⟩
  intro hline
  have hedges := M.serialAt_edges_eq_of_same_atom_line hpath
    (line := M.lineOfEdge (M.portEdge pair.first))
    rfl hline.symm hfirstSerial hsecondSerial
  have hports : pair.first = pair.second :=
    hpath.eq_port_of_same_edge_on_side hedges.1
      ((M.mem_bottomPortsAt atom pair.first).mp pair.first_mem).2
      ((M.mem_bottomPortsAt atom pair.second).mp pair.second_mem).2
  exact pair.first_ne_second hports

/-- Serial passage through an O-atom does not change the exact deleted
cluster owner of a branch. -/
theorem deletedClusterOfEdge_eq_of_oSerialAt
    (M : RawIncidence) (atom : M.OAtom)
    {lower upper : M.Edge} (hserial : M.SerialAt atom.1 lower upper) :
    M.deletedClusterOfEdge lower = M.deletedClusterOfEdge upper := by
  rw [M.deletedClusterOfEdge_eq_iff]
  exact Relation.EqvGen.rel _ _
    (Or.inr (Or.inl ⟨atom.1, atom.2, hserial⟩))

/-- The deleted-cluster owner attached to one bottom branch port. -/
def deletedClusterOfBottomPort (M : RawIncidence) (port : M.Port) :
    M.DeletedCluster :=
  M.deletedClusterOfEdge (M.portEdge port)

/-! ## Endpoint pair and graph -/

/-- The unordered deleted-cluster endpoints of one O-atom.

The two entries may coincide.  Such an O-atom is a literal loop in the
auxiliary multigraph. -/
def deletedClusterEndpoints (M : RawIncidence)
    (hbottom : M.AtomsHaveTwoBottomPorts) (atom : M.OAtom) :
    Sym2 M.DeletedCluster :=
  let pair := M.bottomPortPair hbottom atom.1
  Sym2.mk (M.deletedClusterOfBottomPort pair.first)
    (M.deletedClusterOfBottomPort pair.second)

/-- Endpoint computation is independent of the chosen exhaustive bottom-port
presentation. -/
theorem deletedClusterEndpoints_eq_pair
    (M : RawIncidence) (hbottom : M.AtomsHaveTwoBottomPorts)
    (atom : M.OAtom) (pair : M.BottomPortPair atom.1) :
    M.deletedClusterEndpoints hbottom atom =
      Sym2.mk (M.deletedClusterOfBottomPort pair.first)
        (M.deletedClusterOfBottomPort pair.second) := by
  let selected := M.bottomPortPair hbottom atom.1
  change Sym2.map M.deletedClusterOfBottomPort
      (Sym2.mk selected.first selected.second) =
    Sym2.map M.deletedClusterOfBottomPort
      (Sym2.mk pair.first pair.second)
  rw [selected.sym2_eq pair]

/-- The exact auxiliary multigraph after deleting every O-atom.  Its edge
carrier is definitionally the complete O-atom identity subtype. -/
def deletedClusterGraph (M : RawIncidence)
    (hbottom : M.AtomsHaveTwoBottomPorts) :
    FiniteUndirectedMultigraph M.DeletedCluster M.OAtom where
  endpoints := M.deletedClusterEndpoints hbottom

/-- The auxiliary edge carrier counts every O-atom, including loops and
parallel O-atoms, exactly once. -/
theorem deletedClusterGraph_edge_card_eq_overlapAtoms_card
    (M : RawIncidence) :
    Fintype.card M.OAtom = M.overlapAtoms.card := by
  simpa [oAtomFinset] using M.card_oAtomFinset_eq_overlapAtoms

/-! ## Exact endpoint classification -/

/-- An ordered presentation of the two distinct serial branches through an
O-atom and their deleted-cluster owners.  The endpoint order is only a
presentation; the graph records its symmetric quotient. -/
def OAtomJoinsDeletedClusters (M : RawIncidence) (atom : M.OAtom)
    (first second : M.DeletedCluster) : Prop :=
  ∃ firstLower firstUpper secondLower secondUpper : M.Edge,
    M.SerialAt atom.1 firstLower firstUpper ∧
      M.SerialAt atom.1 secondLower secondUpper ∧
      M.lineOfEdge firstLower ≠ M.lineOfEdge secondLower ∧
      M.deletedClusterOfEdge firstLower = first ∧
      M.deletedClusterOfEdge secondLower = second

/-- Joining deleted clusters is symmetric in the displayed endpoints. -/
theorem oAtomJoinsDeletedClusters_symm (M : RawIncidence)
    (atom : M.OAtom) {first second : M.DeletedCluster}
    (hjoins : M.OAtomJoinsDeletedClusters atom first second) :
    M.OAtomJoinsDeletedClusters atom second first := by
  rcases hjoins with
    ⟨firstLower, firstUpper, secondLower, secondUpper,
      hfirst, hsecond, hlines, hfirstOwner, hsecondOwner⟩
  exact ⟨secondLower, secondUpper, firstLower, firstUpper,
    hsecond, hfirst, hlines.symm, hsecondOwner, hfirstOwner⟩

/-- Exact endpoint theorem: the graph endpoint pair is precisely the pair of
deleted clusters owned by the two serial branches of the O-atom. -/
theorem deletedClusterEndpoints_eq_iff
    (M : RawIncidence) (hpath : M.LinePathWellFormed)
    (hbottom : M.AtomsHaveTwoBottomPorts) (atom : M.OAtom)
    (first second : M.DeletedCluster) :
    M.deletedClusterEndpoints hbottom atom = Sym2.mk first second ↔
      M.OAtomJoinsDeletedClusters atom first second := by
  let pair := M.bottomPortPair hbottom atom.1
  have hpairEndpoints := M.deletedClusterEndpoints_eq_pair hbottom atom pair
  constructor
  · intro hendpoints
    rcases hpath.exists_serialAt_portEdge pair.first_mem with
      ⟨firstUpper, hfirstSerial⟩
    rcases hpath.exists_serialAt_portEdge pair.second_mem with
      ⟨secondUpper, hsecondSerial⟩
    have hpresentation :
        Sym2.mk (M.deletedClusterOfBottomPort pair.first)
            (M.deletedClusterOfBottomPort pair.second) =
          Sym2.mk first second :=
      hpairEndpoints.symm.trans hendpoints
    rcases Sym2.eq_iff.mp hpresentation with hdirect | hswap
    · exact ⟨M.portEdge pair.first, firstUpper,
        M.portEdge pair.second, secondUpper,
        hfirstSerial, hsecondSerial, pair.lineOfPortEdge_ne hpath,
        hdirect.1, hdirect.2⟩
    · exact ⟨M.portEdge pair.second, secondUpper,
        M.portEdge pair.first, firstUpper,
        hsecondSerial, hfirstSerial, (pair.lineOfPortEdge_ne hpath).symm,
        hswap.2, hswap.1⟩
  · rintro ⟨firstLower, firstUpper, secondLower, secondUpper,
      hfirstSerial, hsecondSerial, hlines, hfirstOwner, hsecondOwner⟩
    rcases hfirstSerial.1 with ⟨firstPort, hfirstPort, hfirstEdge⟩
    rcases hsecondSerial.1 with ⟨secondPort, hsecondPort, hsecondEdge⟩
    have hfirstBottom : firstPort ∈ M.bottomPortsAt atom.1 := by
      simpa [M.mem_bottomPortsAt] using hfirstPort
    have hsecondBottom : secondPort ∈ M.bottomPortsAt atom.1 := by
      simpa [M.mem_bottomPortsAt] using hsecondPort
    have hportsNe : firstPort ≠ secondPort := by
      intro hports
      apply hlines
      rw [← hfirstEdge, ← hsecondEdge, hports]
    let branchPair : M.BottomPortPair atom.1 :=
      ⟨firstPort, secondPort, hportsNe, by
        have hpairEq : ({firstPort, secondPort} : Finset M.Port) =
            M.bottomPortsAt atom.1 := by
          apply Finset.eq_of_subset_of_card_le
          · intro port hport
            simp only [Finset.mem_insert, Finset.mem_singleton] at hport
            rcases hport with rfl | rfl
            · exact hfirstBottom
            · exact hsecondBottom
          · rw [hbottom atom.1]
            simp [hportsNe]
        exact hpairEq.symm⟩
    rw [M.deletedClusterEndpoints_eq_pair hbottom atom branchPair]
    change Sym2.mk (M.deletedClusterOfEdge (M.portEdge firstPort))
        (M.deletedClusterOfEdge (M.portEdge secondPort)) =
      Sym2.mk first second
    rw [hfirstEdge, hsecondEdge, hfirstOwner, hsecondOwner]

/-- Graph-level form of the exact endpoint theorem. -/
theorem deletedClusterGraph_connects_iff
    (M : RawIncidence) (hpath : M.LinePathWellFormed)
    (hbottom : M.AtomsHaveTwoBottomPorts) (atom : M.OAtom)
    (first second : M.DeletedCluster) :
    (M.deletedClusterGraph hbottom).Connects atom first second ↔
      M.OAtomJoinsDeletedClusters atom first second := by
  exact M.deletedClusterEndpoints_eq_iff hpath hbottom atom first second

/-- A deleted cluster occurs in the endpoint pair exactly when it owns one
serial branch through the O-atom. -/
theorem mem_deletedClusterEndpoints_iff
    (M : RawIncidence) (hpath : M.LinePathWellFormed)
    (hbottom : M.AtomsHaveTwoBottomPorts) (atom : M.OAtom)
    (cluster : M.DeletedCluster) :
    cluster ∈ M.deletedClusterEndpoints hbottom atom ↔
      ∃ lower upper : M.Edge,
        M.SerialAt atom.1 lower upper ∧
          M.deletedClusterOfEdge lower = cluster := by
  let pair := M.bottomPortPair hbottom atom.1
  rw [M.deletedClusterEndpoints_eq_pair hbottom atom pair]
  constructor
  · intro hcluster
    simp only [Sym2.mem_iff] at hcluster
    rcases hcluster with hfirst | hsecond
    · rcases hpath.exists_serialAt_portEdge pair.first_mem with
        ⟨upper, hserial⟩
      exact ⟨M.portEdge pair.first, upper, hserial, hfirst.symm⟩
    · rcases hpath.exists_serialAt_portEdge pair.second_mem with
        ⟨upper, hserial⟩
      exact ⟨M.portEdge pair.second, upper, hserial, hsecond.symm⟩
  · rintro ⟨lower, upper, hserial, howner⟩
    rcases hserial.1 with ⟨port, hport, hedge⟩
    have hbottomPort : port ∈ M.bottomPortsAt atom.1 := by
      simpa [M.mem_bottomPortsAt] using hport
    rcases pair.eq_first_or_eq_second hbottomPort with rfl | rfl
    · simp [deletedClusterOfBottomPort, hedge, howner]
    · simp [deletedClusterOfBottomPort, hedge, howner]

/-- Loop classification, retaining O-atoms whose two branches lie in the
same deleted cluster. -/
theorem deletedClusterEndpoints_isLoop_iff
    (M : RawIncidence) (hpath : M.LinePathWellFormed)
    (hbottom : M.AtomsHaveTwoBottomPorts) (atom : M.OAtom)
    (cluster : M.DeletedCluster) :
    M.deletedClusterEndpoints hbottom atom = Sym2.mk cluster cluster ↔
      M.OAtomJoinsDeletedClusters atom cluster cluster :=
  M.deletedClusterEndpoints_eq_iff hpath hbottom atom cluster cluster

/-- The two selected branches exhaust every serial branch through the same
O-atom at the level of particle-line identities. -/
theorem BottomPortPair.serialBranch_line_eq_first_or_second
    {M : RawIncidence} {atom : M.Atom} (pair : M.BottomPortPair atom)
    {lower upper : M.Edge} (hserial : M.SerialAt atom lower upper) :
    M.lineOfEdge lower = M.lineOfEdge (M.portEdge pair.first) ∨
      M.lineOfEdge lower = M.lineOfEdge (M.portEdge pair.second) := by
  rcases hserial.1 with ⟨port, hport, hedge⟩
  have hbottomPort : port ∈ M.bottomPortsAt atom := by
    simpa [M.mem_bottomPortsAt] using hport
  rcases pair.eq_first_or_eq_second hbottomPort with hfirst | hsecond
  · left
    rw [← hedge, hfirst]
  · right
    rw [← hedge, hsecond]

end

end RawIncidence

end Boltzmann.Molecule
