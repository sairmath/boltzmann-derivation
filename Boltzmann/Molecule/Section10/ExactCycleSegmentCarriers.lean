module

public import Boltzmann.Molecule.Section10.ExactLayerCycleLocalization
public import Boltzmann.Molecule.MaximalOvSegmentCollisionBoundaries
public import Boltzmann.Molecule.LayerCSkeletonBondCAnchors

/-!
# Literal cycle carriers and maximal ov-segment closure

Proposition 10.4(3), locked source pages 96--97. The original bond cycle
is retained, and seriality at its original O-atoms is used to recover the
complete maximal ov-segment blocks. No physical realization is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData

noncomputable section

variable (data : MoleculeData) (hdata : data.WellFormed)

private theorem rooted_cycle_presentation {α : Type*} (cycle : Cycle α)
    (entry : α) (member : entry ∈ cycle) :
    ∃ rest : List α, cycle = (entry :: rest : List α) := by
  induction cycle using Quotient.inductionOn' with | _ entries =>
    obtain ⟨first, last, eq⟩ := List.mem_iff_append.mp (show entry ∈ entries from member)
    subst entries
    refine ⟨last ++ first, ?_⟩
    apply Quotient.sound
    exact ⟨first.length, by
      simpa only [List.cons_append] using List.rotate_append_length_eq first (entry :: last)⟩

private theorem cycle_nodup_of_map {α β : Type*} (cycle : Cycle α) (f : α → β)
    (nodup : (cycle.map f).Nodup) : cycle.Nodup := by
  induction cycle using Quotient.inductionOn' with | _ entries =>
    exact List.Nodup.of_map f (show (entries.map f).Nodup from nodup)

private theorem cycle_mem_toFinset {α : Type*} [DecidableEq α]
    (cycle : Cycle α) (entry : α) : entry ∈ cycle.toFinset ↔ entry ∈ cycle := by
  induction cycle using Quotient.inductionOn' with | _ entries =>
    exact List.mem_toFinset

private theorem cycle_next_of_presentation {α : Type*} [DecidableEq α]
    (cycle : Cycle α) (entry next : α) (rest : List α)
    (presentation : cycle = (entry :: next :: rest : List α))
    (nodup : cycle.Nodup) (member : entry ∈ cycle) :
    cycle.next nodup entry member = next := by
  subst cycle
  change List.next (entry :: next :: rest) entry member = next
  exact List.next_cons_cons_eq rest entry next member

private theorem cycle_prev_of_presentation {α : Type*} [DecidableEq α]
    (cycle : Cycle α) (entry : α) (rest : List α)
    (presentation : cycle = (entry :: rest : List α))
    (nodup : cycle.Nodup) (member : entry ∈ cycle) (nonempty : rest ≠ []) :
    cycle.prev nodup entry member = rest.getLast nonempty := by
  subst cycle
  change List.prev (entry :: rest) entry _ = _
  rw [List.prev_getLast_cons]
  exact List.getLast_cons nonempty

/-- The original cycle entries are duplicate-free, as follows already
from their duplicate-free original atom projection. -/
theorem ExactLayerBondCycle.entries_nodup
    {layer : AtomLayer data.layers.bounds} (cycle : data.ExactLayerBondCycle layer) :
    cycle.entries.Nodup :=
  cycle_nodup_of_map cycle.entries Prod.fst cycle.atomNodup

/-- The finite set of original edge identities on the genuine cycle. -/
def ExactLayerBondCycle.edgeSet
    {layer : AtomLayer data.layers.bounds} (cycle : data.ExactLayerBondCycle layer) :
    Finset data.incidence.Edge :=
  (cycle.entries.map fun entry => entry.2.1).toFinset

/-- The finite set of original atom identities on the genuine cycle. -/
def ExactLayerBondCycle.atomSet
    {layer : AtomLayer data.layers.bounds} (cycle : data.ExactLayerBondCycle layer) :
    Finset data.incidence.Atom :=
  (cycle.entries.map Prod.fst).toFinset

@[simp] theorem ExactLayerBondCycle.mem_edgeSet
    {layer : AtomLayer data.layers.bounds} (cycle : data.ExactLayerBondCycle layer)
    (edge : data.incidence.Edge) :
    edge ∈ cycle.edgeSet data ↔ ∃ entry ∈ cycle.entries, entry.2.1 = edge := by
  exact (cycle_mem_toFinset _ edge).trans Cycle.mem_map

@[simp] theorem ExactLayerBondCycle.mem_atomSet
    {layer : AtomLayer data.layers.bounds} (cycle : data.ExactLayerBondCycle layer)
    (atom : data.incidence.Atom) :
    atom ∈ cycle.atomSet data ↔ ∃ entry ∈ cycle.entries, entry.1 = atom := by
  exact (cycle_mem_toFinset _ atom).trans Cycle.mem_map

private theorem ExactLayerBondCycle.next_connected
    {layer : AtomLayer data.layers.bounds} (cycle : data.ExactLayerBondCycle layer)
    (entry : data.incidence.Atom × data.incidence.BondEdge)
    (member : entry ∈ cycle.entries) :
    let next := cycle.entries.next (cycle.entries_nodup data) entry member
    data.incidence.ParentVia entry.2.1 entry.1 next.1 ∨
      data.incidence.ParentVia entry.2.1 next.1 entry.1 := by
  classical
  obtain ⟨rest, presentation⟩ := rooted_cycle_presentation cycle.entries entry member
  have length := cycle.two_le
  rw [presentation, Cycle.length_coe, List.length_cons] at length
  cases rest with
  | nil => simp at length
  | cons next tail =>
      have chain := cycle.connected
      rw [presentation, Cycle.chain_coe_cons] at chain
      have nextEq : cycle.entries.next (cycle.entries_nodup data) entry member = next := by
        exact cycle_next_of_presentation cycle.entries entry next tail presentation _ _
      simpa only [nextEq] using chain.rel

private theorem ExactLayerBondCycle.serial_prev
    {layer : AtomLayer data.layers.bounds} (cycle : data.ExactLayerBondCycle layer)
    (forest : data.ExactLayerClusterGraphIsForest hdata layer)
    (entry : data.incidence.Atom × data.incidence.BondEdge)
    (member : entry ∈ cycle.entries) (kind : data.incidence.atomKind entry.1 = .O) :
    let previous := cycle.entries.prev (cycle.entries_nodup data) entry member
    data.incidence.SerialAt entry.1 entry.2.1 previous.2.1 ∨
      data.incidence.SerialAt entry.1 previous.2.1 entry.2.1 := by
  classical
  obtain ⟨rest, nonempty, presentation, serial⟩ :=
    cycle.serial_at_O data hdata forest entry member kind
  have previousEq : cycle.entries.prev (cycle.entries_nodup data) entry member =
      rest.getLast nonempty := by
    exact cycle_prev_of_presentation cycle.entries entry rest presentation _ _ nonempty
  simpa only [previousEq] using serial

include hdata in
private theorem ExactLayerBondCycle.incident_atom_eq
    {layer : AtomLayer data.layers.bounds} (cycle : data.ExactLayerBondCycle layer)
    (entry : data.incidence.Atom × data.incidence.BondEdge)
    (member : entry ∈ cycle.entries)
    {atom : data.incidence.Atom} {side : Side}
    (incidence : data.incidence.EdgeAtAtomOnSide atom side entry.2.1) :
    atom = entry.1 ∨
      atom = (cycle.entries.next (cycle.entries_nodup data) entry member).1 := by
  classical
  rcases cycle.next_connected data entry member with forward | backward
  · cases side with
    | bottom => exact Or.inl (hdata.linePathWellFormed.eq_atom_of_edgeAtAtomOnSide incidence forward.2.1)
    | top => exact Or.inr (hdata.linePathWellFormed.eq_atom_of_edgeAtAtomOnSide incidence forward.2.2)
  · cases side with
    | bottom => exact Or.inr (hdata.linePathWellFormed.eq_atom_of_edgeAtAtomOnSide incidence backward.2.1)
    | top => exact Or.inl (hdata.linePathWellFormed.eq_atom_of_edgeAtAtomOnSide incidence backward.2.2)

private theorem ExactLayerBondCycle.serial_pair_on_cycle
    {layer : AtomLayer data.layers.bounds} (cycle : data.ExactLayerBondCycle layer)
    (forest : data.ExactLayerClusterGraphIsForest hdata layer)
    {edge : data.incidence.Edge} (member : edge ∈ cycle.edgeSet data)
    {atom : data.incidence.Atom} {side : Side}
    (incidence : data.incidence.EdgeAtAtomOnSide atom side edge)
    (kind : data.incidence.atomKind atom = .O) :
    ∃ lower upper : data.incidence.Edge,
      data.incidence.SerialAt atom lower upper ∧
        lower ∈ cycle.edgeSet data ∧ upper ∈ cycle.edgeSet data ∧
        data.incidence.lineOfEdge lower = data.incidence.lineOfEdge edge := by
  classical
  obtain ⟨entry, included, rfl⟩ := (cycle.mem_edgeSet data edge).mp member
  have entryEdge : entry.2.1 ∈ cycle.edgeSet data :=
    (cycle.mem_edgeSet data _).mpr ⟨entry, included, rfl⟩
  rcases cycle.incident_atom_eq data hdata entry included incidence with first | second
  · subst atom
    let previous := cycle.entries.prev (cycle.entries_nodup data) entry included
    have previousEdge : previous.2.1 ∈ cycle.edgeSet data :=
      (cycle.mem_edgeSet data _).mpr
        ⟨previous, Cycle.prev_mem _ _ _ _, rfl⟩
    rcases cycle.serial_prev data hdata forest entry included kind with serial | serial
    · exact ⟨entry.2.1, previous.2.1, serial, entryEdge, previousEdge, rfl⟩
    · exact ⟨previous.2.1, entry.2.1, serial, previousEdge, entryEdge, serial.2.2⟩
  · subst atom
    let next := cycle.entries.next (cycle.entries_nodup data) entry included
    have nextMember : next ∈ cycle.entries := Cycle.next_mem _ _ _ _
    have nextEdge : next.2.1 ∈ cycle.edgeSet data :=
      (cycle.mem_edgeSet data _).mpr ⟨next, nextMember, rfl⟩
    have serial := cycle.serial_prev data hdata forest next nextMember kind
    have previousEq : cycle.entries.prev (cycle.entries_nodup data) next nextMember = entry :=
      Cycle.prev_next _ _ _ _
    dsimp only at serial
    rw [previousEq] at serial
    rcases serial with serial | serial
    · exact ⟨next.2.1, entry.2.1, serial, nextEdge, entryEdge, serial.2.2⟩
    · exact ⟨entry.2.1, next.2.1, serial, entryEdge, nextEdge, rfl⟩

/-- Original cycle edges are closed under serial passage through any
original O-atom. This is the finite carrier form of cutting at C-atoms. -/
theorem ExactLayerBondCycle.edgeSet_closed_oSerialAdjacent
    {layer : AtomLayer data.layers.bounds} (cycle : data.ExactLayerBondCycle layer)
    (forest : data.ExactLayerClusterGraphIsForest hdata layer)
    {first second : data.incidence.Edge} (member : first ∈ cycle.edgeSet data)
    (adjacent : data.incidence.OSerialAdjacent first second) :
    second ∈ cycle.edgeSet data := by
  rcases adjacent with ⟨atom, kind, serial⟩ | ⟨atom, kind, serial⟩
  · obtain ⟨lower, upper, cycleSerial, _lowerMem, upperMem, owner⟩ :=
      cycle.serial_pair_on_cycle data hdata forest member serial.1 kind
    have equal := RawIncidence.serialAt_edges_eq_of_same_atom_line
      hdata.linePathWellFormed rfl owner serial cycleSerial
    exact equal.2.symm ▸ upperMem
  · obtain ⟨lower, upper, cycleSerial, lowerMem, _upperMem, owner⟩ :=
      cycle.serial_pair_on_cycle data hdata forest member serial.2.1 kind
    have equal := RawIncidence.serialAt_edges_eq_of_same_atom_line
      hdata.linePathWellFormed serial.2.2 owner serial cycleSerial
    exact equal.1.symm ▸ lowerMem

/-- A maximal ov-segment meeting the original cycle is entirely contained
in its literal edge set; no segment edge can leave the cycle. -/
theorem ExactLayerBondCycle.maximalOvSegmentEdges_subset
    {layer : AtomLayer data.layers.bounds} (cycle : data.ExactLayerBondCycle layer)
    (forest : data.ExactLayerClusterGraphIsForest hdata layer)
    {first : data.incidence.Edge} (member : first ∈ cycle.edgeSet data) :
    data.incidence.maximalOvSegmentEdges first ⊆ cycle.edgeSet data := by
  intro second included
  have reach := (data.incidence.mem_maximalOvSegmentEdges first second).mp included
  clear included
  induction reach with
  | refl => exact member
  | tail _ adjacent ih => exact cycle.edgeSet_closed_oSerialAdjacent data hdata forest ih adjacent

/-- Both actual endpoint atoms of every literal cycle bond belong to the
same original cycle. Both endpoint slots and their sides are retained. -/
theorem ExactLayerBondCycle.edge_endpoints
    {layer : AtomLayer data.layers.bounds} (cycle : data.ExactLayerBondCycle layer)
    {edge : data.incidence.Edge} (member : edge ∈ cycle.edgeSet data) :
    ∃ lower upper : data.incidence.Atom,
      lower ∈ cycle.atomSet data ∧ upper ∈ cycle.atomSet data ∧
        data.incidence.EdgeAtAtomOnSide lower .top edge ∧
        data.incidence.EdgeAtAtomOnSide upper .bottom edge := by
  classical
  obtain ⟨entry, included, rfl⟩ := (cycle.mem_edgeSet data edge).mp member
  let next := cycle.entries.next (cycle.entries_nodup data) entry included
  have entryMem : entry.1 ∈ cycle.atomSet data :=
    (cycle.mem_atomSet data _).mpr ⟨entry, included, rfl⟩
  have nextMem : next.1 ∈ cycle.atomSet data :=
    (cycle.mem_atomSet data _).mpr ⟨next, Cycle.next_mem _ _ _ _, rfl⟩
  rcases cycle.next_connected data entry included with forward | backward
  · exact ⟨next.1, entry.1, nextMem, entryMem, forward.2.2, forward.2.1⟩
  · exact ⟨entry.1, next.1, entryMem, nextMem, backward.2.2, backward.2.1⟩

include hdata in
/-- Every actual incidence of a cycle edge is at an original cycle atom. -/
theorem ExactLayerBondCycle.atom_mem_of_edge_incidence
    {layer : AtomLayer data.layers.bounds} (cycle : data.ExactLayerBondCycle layer)
    {edge : data.incidence.Edge} (member : edge ∈ cycle.edgeSet data)
    {atom : data.incidence.Atom} {side : Side}
    (incidence : data.incidence.EdgeAtAtomOnSide atom side edge) :
    atom ∈ cycle.atomSet data := by
  obtain ⟨lower, upper, lowerMem, upperMem, lowerInc, upperInc⟩ :=
    cycle.edge_endpoints data member
  cases side with
  | bottom => exact (hdata.linePathWellFormed.eq_atom_of_edgeAtAtomOnSide incidence upperInc).symm ▸ upperMem
  | top => exact (hdata.linePathWellFormed.eq_atom_of_edgeAtAtomOnSide incidence lowerInc).symm ▸ lowerMem

/-- The literal cycle atom set stays in the displayed physical layer. -/
theorem ExactLayerBondCycle.atomSet_layer
    {layer : AtomLayer data.layers.bounds} (cycle : data.ExactLayerBondCycle layer)
    {atom : data.incidence.Atom} (member : atom ∈ cycle.atomSet data) :
    data.layers.atomLayer atom = layer := by
  obtain ⟨entry, included, rfl⟩ := (cycle.mem_atomSet data atom).mp member
  exact cycle.inLayer entry included

end

end Boltzmann.Molecule.MoleculeData
