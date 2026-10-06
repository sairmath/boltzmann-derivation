module

public import Boltzmann.Molecule.Section10.ExactLayerCyclePaths
public import Mathlib.Data.List.Cycle

/-!
# Genuine layer cycles: one exact cluster and O-seriality

Source: Proposition 10.4(3) and Figure 18, printed pages 96--97. The cycle
witness is a cyclic list of literal atom/bond identities. Both projections
are duplicate-free, and every cyclic step is the actual ParentVia relation.
Parallel two-edge cycles are retained. One-edge loops cannot be molecule
bonds by ParentAcyclic. The auxiliary forest is the exact multigraph,
including every original O-atom identity.

Deleting an O-atom from this genuine cycle gives an actual punctured bond
path, so the previous module forces seriality. Following successive cycle
bonds then yields one exact cluster owner. Its C-atom owner is identified
literally, and existence of a C-atom follows from the highest atom and
parent acyclicity. No closed-walk or circuit-rank inequality is substituted
for a genuine cycle witness.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.Molecule.MoleculeData
noncomputable section
attribute [local instance] Classical.propDecidable
variable (data : MoleculeData) (hdata : data.WellFormed)

private theorem layerLine_cluster_eq_of_val_eq
    (layer : AtomLayer data.layers.bounds)
    (first second : data.ExactLayerLine layer) (same : first.1 = second.1) :
    data.exactLayerClusterOfLine layer first = data.exactLayerClusterOfLine layer second :=
  congrArg (data.exactLayerClusterOfLine layer) (Subtype.ext same)

/-- A genuine finite single-layer bond cycle. Both carriers consist of
ORIGINAL identities, with no repeated atom or bond. Parallel two-bond cycles
are retained. The cyclic adjacency includes the last-to-first edge. -/
structure ExactLayerBondCycle (layer : AtomLayer data.layers.bounds) where
  entries : Cycle (data.incidence.Atom × data.incidence.BondEdge)
  atomNodup : (entries.map Prod.fst).Nodup
  bondNodup : (entries.map Prod.snd).Nodup
  two_le : 2 ≤ entries.length
  inLayer : ∀ entry ∈ entries, data.layers.atomLayer entry.1 = layer
  connected : entries.Chain (fun first second =>
    data.incidence.ParentVia first.2.1 first.1 second.1 ∨
    data.incidence.ParentVia first.2.1 second.1 first.1)

private theorem cycle_eq_cons_of_mem {α : Type*} (cycle : Cycle α) (a : α) (mem : a ∈ cycle) :
    ∃ rest : List α, cycle = (a :: rest : List α) := by
  induction cycle using Quotient.inductionOn' with | _ entries =>
    obtain ⟨first, last, eq⟩ := List.mem_iff_append.mp (show a ∈ entries from mem)
    subst entries
    refine ⟨last ++ first, ?_⟩
    apply Quotient.sound
    exact ⟨first.length, by simpa only [List.cons_append] using List.rotate_append_length_eq first (a :: last)⟩

private theorem cycle_chain_sameComponent
    (layer : AtomLayer data.layers.bounds) (omitted : data.incidence.Atom)
    (entries : List (data.incidence.Atom × data.incidence.BondEdge))
    (chain : entries.IsChain (fun first second =>
      data.incidence.ParentVia first.2.1 first.1 second.1 ∨
      data.incidence.ParentVia first.2.1 second.1 first.1))
    (selected : ∀ entry ∈ entries,
      entry.1 ∈ (data.layers.atomsAt layer).erase omitted)
    (hne : entries ≠ []) :
    data.incidence.SameBondComponentWithin ((data.layers.atomsAt layer).erase omitted)
      ⟨(entries.head hne).1, selected _ (List.head_mem hne)⟩
      ⟨(entries.getLast hne).1, selected _ (List.getLast_mem hne)⟩ := by
  induction entries with
  | nil => exact False.elim (hne rfl)
  | cons first rest ih =>
      cases rest with
      | nil => exact Relation.EqvGen.refl _
      | cons second rest =>
          have hs := ih chain.tail (fun entry mem => selected entry (List.mem_cons_of_mem _ mem))
            (List.cons_ne_nil _ _)
          have hadj : data.incidence.BondAdjacent first.1 second.1 := by
            rcases chain.rel with hp | hp
            · exact Or.inl ⟨first.2.1, hp⟩
            · exact Or.inr ⟨first.2.1, hp⟩
          have step : data.incidence.SameBondComponentWithin
              ((data.layers.atomsAt layer).erase omitted)
              ⟨first.1, selected first (by simp)⟩ ⟨second.1, selected second (by simp)⟩ :=
            Relation.EqvGen.rel _ _ hadj
          exact Relation.EqvGen.trans _ _ _ step hs


private theorem ExactLayerBondCycle.serial_head
    {layer : AtomLayer data.layers.bounds} (cycle : data.ExactLayerBondCycle layer)
    (forest : data.ExactLayerClusterGraphIsForest hdata layer)
    (head : data.incidence.Atom × data.incidence.BondEdge)
    (rest : List (data.incidence.Atom × data.incidence.BondEdge))
    (presentation : cycle.entries = (head :: rest : List _))
    (nonempty : rest ≠ []) (kind : data.incidence.atomKind head.1 = .O) :
    data.incidence.SerialAt head.1 head.2.1 (rest.getLast nonempty).2.1 ∨
      data.incidence.SerialAt head.1 (rest.getLast nonempty).2.1 head.2.1 := by
  have headMem : head ∈ cycle.entries := by rw [presentation]; simp
  have hnAtoms : (head.1 :: rest.map Prod.fst).Nodup := by
    simpa only [presentation, Cycle.map_coe, List.map_cons, Cycle.nodup_coe_iff] using cycle.atomNodup
  have hnBonds : (head.2 :: rest.map Prod.snd).Nodup := by
    simpa only [presentation, Cycle.map_coe, List.map_cons, Cycle.nodup_coe_iff] using cycle.bondNodup
  have selected (entry : data.incidence.Atom × data.incidence.BondEdge) (mem : entry ∈ rest) :
      entry.1 ∈ (data.layers.atomsAt layer).erase head.1 := by
    apply Finset.mem_erase.mpr
    constructor
    · intro eq
      exact (List.nodup_cons.mp hnAtoms).1 (eq ▸ List.mem_map_of_mem mem)
    · exact (data.layers.mem_atomsAt _ _).mpr
        (cycle.inLayer entry (by rw [presentation]; exact List.mem_cons_of_mem _ mem))
  have different : head.2.1 ≠ (rest.getLast nonempty).2.1 := by
    intro eq
    have heq : head.2 = (rest.getLast nonempty).2 := Subtype.ext eq
    exact (List.nodup_cons.mp hnBonds).1 (heq.symm ▸ List.mem_map_of_mem (List.getLast_mem nonempty))
  have chain := cycle.connected
  rw [presentation, Cycle.chain_coe_cons] at chain
  let last := rest.getLast nonempty
  have closing := chain.tail.rel_getLast_head_of_append nonempty (List.cons_ne_nil head [])
  have hlastSide : ∃ side, data.incidence.EdgeAtAtomOnSide head.1 side last.2.1 := by
    rcases closing with hp | hp
    · exact ⟨.top, hp.2.2⟩
    · exact ⟨.bottom, hp.2.1⟩
  have hlastLine : data.incidence.AtomOnLine last.1 (data.incidence.lineOfEdge last.2.1) := by
    rcases closing with hp | hp
    · exact (data.incidence.parentVia_atomsOnLine hp).1
    · exact (data.incidence.parentVia_atomsOnLine hp).2
  cases rest with
  | nil => exact False.elim (nonempty rfl)
  | cons next tail =>
      have firstSide : ∃ side, data.incidence.EdgeAtAtomOnSide head.1 side head.2.1 := by
        rcases chain.rel with hp | hp
        · exact ⟨.bottom, hp.2.1⟩
        · exact ⟨.top, hp.2.2⟩
      have firstLine : data.incidence.AtomOnLine next.1 (data.incidence.lineOfEdge head.2.1) := by
        rcases chain.rel with hp | hp
        · exact (data.incidence.parentVia_atomsOnLine hp).2
        · exact (data.incidence.parentVia_atomsOnLine hp).1
      have path := data.cycle_chain_sameComponent layer head.1 (next :: tail)
        chain.tail.left_of_append selected nonempty
      let omitted : data.LayerOAtom layer := ⟨⟨head.1, kind⟩, cycle.inLayer head headMem⟩
      exact data.exactLayer_serial_at_O_of_avoiding_connection hdata layer omitted forest
        head.2.1 last.2.1 different firstSide hlastSide
        ⟨next.1, last.1, selected next (List.mem_cons_self), selected last (List.getLast_mem nonempty),
          firstLine, hlastLine, path⟩


private theorem ExactLayerBondCycle.entry_incidence
    {layer : AtomLayer data.layers.bounds} (cycle : data.ExactLayerBondCycle layer)
    (entry : data.incidence.Atom × data.incidence.BondEdge) (member : entry ∈ cycle.entries) :
    ∃ side, data.incidence.EdgeAtAtomOnSide entry.1 side entry.2.1 := by
  obtain ⟨rest, representation⟩ := cycle_eq_cons_of_mem cycle.entries entry member
  have length := cycle.two_le
  rw [representation, Cycle.length_coe, List.length_cons] at length
  cases rest with
  | nil => simp at length
  | cons next tail =>
      have chain := cycle.connected
      rw [representation, Cycle.chain_coe_cons] at chain
      rcases chain.rel with hp | hp
      · exact ⟨.bottom, hp.2.1⟩
      · exact ⟨.top, hp.2.2⟩

/-- The literal occurring particle line of an original cycle bond. -/
def ExactLayerBondCycle.entryLine
    {layer : AtomLayer data.layers.bounds} (cycle : data.ExactLayerBondCycle layer)
    (entry : data.incidence.Atom × data.incidence.BondEdge) (member : entry ∈ cycle.entries) :
    data.ExactLayerLine layer :=
  data.exactLayerLineOfAtomOnLine hdata layer entry.1 (cycle.inLayer entry member)
    (data.incidence.lineOfEdge entry.2.1)
    (data.atomOnLine_lineOfEdge_of_edgeAtAtomOnSide (cycle.entry_incidence data entry member).choose_spec)

private def ExactLayerBondCycle.entryOwner
    {layer : AtomLayer data.layers.bounds} (cycle : data.ExactLayerBondCycle layer)
    (entry : data.incidence.Atom × data.incidence.BondEdge) (member : entry ∈ cycle.entries) :
    data.ExactLayerCluster layer :=
  data.exactLayerClusterOfLine layer (cycle.entryLine data hdata entry member)

private theorem ExactLayerBondCycle.owner_eq_of_cyclic_head_pair
    {layer : AtomLayer data.layers.bounds} (cycle : data.ExactLayerBondCycle layer)
    (forest : data.ExactLayerClusterGraphIsForest hdata layer)
    (first second : data.incidence.Atom × data.incidence.BondEdge)
    (rest : List (data.incidence.Atom × data.incidence.BondEdge))
    (presentation : cycle.entries = (first :: second :: rest : List _))
    (hf : first ∈ cycle.entries) (hs : second ∈ cycle.entries) :
    cycle.entryOwner data hdata first hf = cycle.entryOwner data hdata second hs := by
  have chain := cycle.connected
  rw [presentation, Cycle.chain_coe_cons] at chain
  have firstAtSecond : data.incidence.AtomOnLine second.1 (data.incidence.lineOfEdge first.2.1) := by
    rcases chain.rel with hp | hp
    · exact (data.incidence.parentVia_atomsOnLine hp).2
    · exact (data.incidence.parentVia_atomsOnLine hp).1
  have secondAtSecond := data.atomOnLine_lineOfEdge_of_edgeAtAtomOnSide
    (cycle.entry_incidence data second hs).choose_spec
  cases kind : data.incidence.atomKind second.1 with
  | C =>
      apply (data.exactLayerClusterOfLine_eq_iff layer _ _).mpr
      exact Relation.EqvGen.rel _ _ ⟨second.1, cycle.inLayer second hs, kind,
        firstAtSecond, secondAtSecond⟩
  | O =>
      have rotated : cycle.entries = (second :: (rest ++ [first]) : List _) :=
        presentation.trans (Cycle.coe_cons_eq_coe_append (second :: rest) first)
      have serial := cycle.serial_head data hdata forest second (rest ++ [first]) rotated
        (by simp) kind
      simp only [List.getLast_append_singleton] at serial
      apply data.layerLine_cluster_eq_of_val_eq
      rcases serial with serial | serial
      · exact serial.2.2.symm
      · exact serial.2.2

private theorem ExactLayerBondCycle.owner_prefix_induction
    {layer : AtomLayer data.layers.bounds} (cycle : data.ExactLayerBondCycle layer)
    (forest : data.ExactLayerClusterGraphIsForest hdata layer)
    (before : List (data.incidence.Atom × data.incidence.BondEdge))
    (current : data.incidence.Atom × data.incidence.BondEdge)
    (rest : List (data.incidence.Atom × data.incidence.BondEdge))
    (presentation : cycle.entries = (before ++ current :: rest : List _))
    (cluster : data.ExactLayerCluster layer)
    (currentMember : current ∈ cycle.entries)
    (currentOwner : cycle.entryOwner data hdata current currentMember = cluster) :
    ∀ entry ∈ current :: rest, ∀ member : entry ∈ cycle.entries,
      cycle.entryOwner data hdata entry member = cluster := by
  induction rest generalizing before current with
  | nil =>
      intro entry mem member
      have eq : entry = current := by simpa only [List.mem_singleton] using mem
      subst entry
      exact currentOwner
  | cons next tail ih =>
      have nextMember : next ∈ cycle.entries := by
        rw [presentation]
        simp only [Cycle.mem_coe_iff]
        exact List.mem_append_right _ (by simp)
      have rotated : cycle.entries = (current :: next :: (tail ++ before) : List _) := by
        apply presentation.trans
        apply Quotient.sound
        exact ⟨before.length, by simpa only [List.cons_append] using
          List.rotate_append_length_eq before (current :: next :: tail)⟩
      have same := cycle.owner_eq_of_cyclic_head_pair data hdata forest current next
        (tail ++ before) rotated currentMember nextMember
      have restPresentation : cycle.entries = ((before ++ [current]) ++ next :: tail : List _) := by
        simpa only [List.append_assoc, List.singleton_append] using presentation
      have tailResult := ih (before ++ [current]) next restPresentation nextMember
        (same.symm.trans currentOwner)
      intro entry mem member
      rcases List.mem_cons.mp mem with eq | mem
      · subst entry
        exact currentOwner
      · exact tailResult entry mem member

/-- Every original bond in one genuine layer cycle has the same exact
cluster owner. The O-atom forest condition is used through actual punctured
paths, retaining all distinct bond and overlap identities. -/
theorem ExactLayerBondCycle.single_cluster
    {layer : AtomLayer data.layers.bounds} (cycle : data.ExactLayerBondCycle layer)
    (forest : data.ExactLayerClusterGraphIsForest hdata layer) :
    ∃ cluster : data.ExactLayerCluster layer,
      ∀ entry, ∀ member : entry ∈ cycle.entries,
        data.exactLayerClusterOfLine layer
          (cycle.entryLine data hdata entry member) = cluster := by
  obtain ⟨entries, representation⟩ := Quotient.exists_rep cycle.entries
  have representation' : cycle.entries = (entries : Cycle _) := representation.symm
  cases entries with
  | nil =>
      have length := cycle.two_le
      rw [representation'] at length
      simp at length
  | cons head rest =>
      have headMember : head ∈ cycle.entries := by rw [representation']; simp
      refine ⟨cycle.entryOwner data hdata head headMember, ?_⟩
      intro entry member
      have mem : entry ∈ head :: rest := by simpa only [representation', Cycle.mem_coe_iff] using member
      exact cycle.owner_prefix_induction data hdata forest [] head rest representation'
        (cycle.entryOwner data hdata head headMember) headMember rfl entry mem member


/-- A genuine layer cycle contains a C-atom. Its highest original atom
cannot be O, since both cycle bonds there would be bottom incidences,
contradicting the seriality already derived from the exact forest. -/
theorem ExactLayerBondCycle.exists_C_atom
    {layer : AtomLayer data.layers.bounds} (cycle : data.ExactLayerBondCycle layer)
    (forest : data.ExactLayerClusterGraphIsForest hdata layer) :
    ∃ entry ∈ cycle.entries, data.incidence.atomKind entry.1 = .C := by
  have inhabited : ∃ entry, entry ∈ cycle.entries := by
    obtain ⟨entries, representation⟩ := Quotient.exists_rep cycle.entries
    cases entries with
    | nil =>
        have length := cycle.two_le
        rw [← representation] at length
        simp at length
    | cons head rest => exact ⟨head, by rw [← representation]; simp⟩
  let A : Set data.incidence.Atom := {atom | ∃ entry ∈ cycle.entries, entry.1 = atom}
  have hA : A.Nonempty := by
    obtain ⟨entry, member⟩ := inhabited
    exact ⟨entry.1, entry, member, rfl⟩
  obtain ⟨atom, ⟨entry, member, eq⟩, minimal⟩ :=
    hdata.parentAcyclic.wellFounded_parent.has_min A hA
  subst atom
  cases kind : data.incidence.atomKind entry.1 with
  | C => exact ⟨entry, member, kind⟩
  | O =>
      obtain ⟨rest, representation⟩ := cycle_eq_cons_of_mem cycle.entries entry member
      have length := cycle.two_le
      rw [representation, Cycle.length_coe, List.length_cons] at length
      have nonempty : rest ≠ [] := by intro h; simp [h] at length
      have serial := cycle.serial_head data hdata forest entry rest representation nonempty kind
      have chain := cycle.connected
      rw [representation, Cycle.chain_coe_cons] at chain
      let last := rest.getLast nonempty
      have lastMember : last ∈ cycle.entries := by
        rw [representation]
        exact List.mem_cons_of_mem _ (List.getLast_mem nonempty)
      have closing := chain.tail.rel_getLast_head_of_append nonempty (List.cons_ne_nil entry [])
      have lastBottom : data.incidence.EdgeAtAtomOnSide entry.1 .bottom last.2.1 := by
        rcases closing with hp | hp
        · exact False.elim (minimal last.1 ⟨last, lastMember, rfl⟩ ⟨last.2.1, hp⟩)
        · exact hp.2.1
      cases rest with
      | nil => exact False.elim (nonempty rfl)
      | cons next tail =>
          have nextMember : next ∈ cycle.entries := by rw [representation]; simp
          have firstBottom : data.incidence.EdgeAtAtomOnSide entry.1 .bottom entry.2.1 := by
            rcases chain.rel with hp | hp
            · exact hp.2.1
            · exact False.elim (minimal next.1 ⟨next, nextMember, rfl⟩ ⟨entry.2.1, hp⟩)
          have impossible (edge : data.incidence.BondEdge)
              (bottom : data.incidence.EdgeAtAtomOnSide entry.1 .bottom edge.1)
              (top : data.incidence.EdgeAtAtomOnSide entry.1 .top edge.1) : False :=
            hdata.parentAcyclic entry.1 (Relation.TransGen.single ⟨edge.1, edge.2, bottom, top⟩)
          rcases serial with serial | serial
          · exact False.elim (impossible last.2 lastBottom serial.2.1)
          · exact False.elim (impossible entry.2 firstBottom serial.2.1)


/-- Every selected O-atom of a genuine cycle has the two serial original
cycle bonds. The displayed list is a rotation of exactly the same cycle. -/
theorem ExactLayerBondCycle.serial_at_O
    {layer : AtomLayer data.layers.bounds} (cycle : data.ExactLayerBondCycle layer)
    (forest : data.ExactLayerClusterGraphIsForest hdata layer)
    (entry : data.incidence.Atom × data.incidence.BondEdge) (member : entry ∈ cycle.entries)
    (kind : data.incidence.atomKind entry.1 = .O) :
    ∃ rest : List (data.incidence.Atom × data.incidence.BondEdge), ∃ nonempty : rest ≠ [],
      cycle.entries = (entry :: rest : List _) ∧
      (data.incidence.SerialAt entry.1 entry.2.1 (rest.getLast nonempty).2.1 ∨
        data.incidence.SerialAt entry.1 (rest.getLast nonempty).2.1 entry.2.1) := by
  obtain ⟨rest, presentation⟩ := cycle_eq_cons_of_mem cycle.entries entry member
  have length := cycle.two_le
  rw [presentation, Cycle.length_coe, List.length_cons] at length
  have nonempty : rest ≠ [] := by intro h; simp [h] at length
  exact ⟨rest, nonempty, presentation,
    cycle.serial_head data hdata forest entry rest presentation nonempty kind⟩

/-- The common owner of all cycle bonds is also literally the canonical
exact cluster of EACH retained C-atom on the cycle. -/
theorem ExactLayerBondCycle.single_cluster_C_atoms
    {layer : AtomLayer data.layers.bounds} (cycle : data.ExactLayerBondCycle layer)
    (forest : data.ExactLayerClusterGraphIsForest hdata layer) :
    ∃ cluster : data.ExactLayerCluster layer,
      (∀ entry, ∀ member : entry ∈ cycle.entries,
        data.exactLayerClusterOfLine layer (cycle.entryLine data hdata entry member) = cluster) ∧
      ∀ entry, ∀ member : entry ∈ cycle.entries,
        ∀ kind : data.incidence.atomKind entry.1 = .C,
          data.exactLayerClusterOfCAtom hdata layer ⟨⟨entry.1, kind⟩, cycle.inLayer entry member⟩ = cluster := by
  obtain ⟨cluster, owners⟩ := cycle.single_cluster data hdata forest
  refine ⟨cluster, owners, ?_⟩
  intro entry member kind
  have touched := data.atomOnLine_lineOfEdge_of_edgeAtAtomOnSide
    (cycle.entry_incidence data entry member).choose_spec
  have bridge := data.exactLayerClusterOfLine_eq_clusterOfCAtom hdata layer
    (⟨⟨entry.1, kind⟩, cycle.inLayer entry member⟩ : data.LayerCAtom layer)
    (data.incidence.lineOfEdge entry.2.1) touched
  exact bridge.symm.trans (owners entry member)


/-- Every original bond in a genuine layer cycle belongs to the canonical
exact cluster of one ACTUAL C-atom occurring on that same cycle. -/
theorem ExactLayerBondCycle.cluster_anchor
    {layer : AtomLayer data.layers.bounds} (cycle : data.ExactLayerBondCycle layer)
    (forest : data.ExactLayerClusterGraphIsForest hdata layer) :
    ∃ anchor : data.LayerCAtom layer,
      (∃ entry ∈ cycle.entries, entry.1 = anchor.1.1) ∧
      ∀ entry, ∀ member : entry ∈ cycle.entries,
        data.exactLayerClusterOfLine layer (cycle.entryLine data hdata entry member) =
          data.exactLayerClusterOfCAtom hdata layer anchor := by
  obtain ⟨entry, member, kind⟩ := cycle.exists_C_atom data hdata forest
  let anchor : data.LayerCAtom layer := ⟨⟨entry.1, kind⟩, cycle.inLayer entry member⟩
  obtain ⟨cluster, owners, cats⟩ := cycle.single_cluster_C_atoms data hdata forest
  refine ⟨anchor, ⟨entry, member, rfl⟩, ?_⟩
  intro other included
  exact (owners other included).trans (cats entry member kind).symm

include hdata in
/-- A literal one-bond loop is impossible by original parent acyclicity.
Thus the genuine cycle carrier's lower length bound discards no molecule
bond loops; parallel two-bond cycles remain admitted. -/
theorem exactLayerBondCycle_singleton_impossible
    (entry : data.incidence.Atom × data.incidence.BondEdge)
    (closed : Cycle.Chain (fun first second : data.incidence.Atom × data.incidence.BondEdge =>
      data.incidence.ParentVia first.2.1 first.1 second.1 ∨
      data.incidence.ParentVia first.2.1 second.1 first.1) ([entry] : List _)) : False := by
  rw [Cycle.chain_singleton] at closed
  rcases closed with direct | reverse
  · exact hdata.parentAcyclic.parent_ne ⟨entry.2.1, direct⟩ rfl
  · exact hdata.parentAcyclic.parent_ne ⟨entry.2.1, reverse⟩ rfl

end
end Boltzmann.Molecule.MoleculeData

namespace Boltzmann.Molecule.LabeledMolecule

/-- Proposition 10.4(3) from source-exact membership: every genuine layer
cycle has one actual C-atom cluster anchor and is serial at every O-atom.
This applies to every physical layer, with original bond identities. -/
theorem exactF_layerCycle_structure
    (M : LabeledMolecule) {parameters : MoleculeData.Definition320Parameters}
    (hF : MoleculeData.ExactIsFRepresentative parameters M)
    (layer : AtomLayer M.data.layers.bounds) (cycle : M.data.ExactLayerBondCycle layer) :
    (∃ anchor : M.data.LayerCAtom layer,
      (∃ entry ∈ cycle.entries, entry.1 = anchor.1.1) ∧
      ∀ entry, ∀ member : entry ∈ cycle.entries,
        M.data.exactLayerClusterOfLine layer (cycle.entryLine M.data M.wellFormed entry member) =
          M.data.exactLayerClusterOfCAtom M.wellFormed layer anchor) ∧
    ∀ entry, ∀ _member : entry ∈ cycle.entries,
      M.data.incidence.atomKind entry.1 = .O →
      ∃ rest : List (M.data.incidence.Atom × M.data.incidence.BondEdge), ∃ nonempty : rest ≠ [],
        cycle.entries = (entry :: rest : List _) ∧
        (M.data.incidence.SerialAt entry.1 entry.2.1 (rest.getLast nonempty).2.1 ∨
          M.data.incidence.SerialAt entry.1 (rest.getLast nonempty).2.1 entry.2.1) := by
  have forest := hF.2.2.2.2.2.1.1 layer
  exact ⟨cycle.cluster_anchor M.data M.wellFormed forest,
    cycle.serial_at_O M.data M.wellFormed forest⟩

end Boltzmann.Molecule.LabeledMolecule

namespace Boltzmann.Molecule.LabeledMolecule

/-- Proposition 10.4(3) from source-exact membership: every genuine layer
cycle has one actual C-atom cluster anchor and is serial at every O-atom.
This applies to every physical layer, with original bond identities. -/
theorem exactFError_layerCycle_structure
    (M : LabeledMolecule) {parameters : MoleculeData.Definition320Parameters}
    (hF : MoleculeData.ExactIsFErrorRepresentative parameters M)
    (layer : AtomLayer M.data.layers.bounds) (cycle : M.data.ExactLayerBondCycle layer) :
    (∃ anchor : M.data.LayerCAtom layer,
      (∃ entry ∈ cycle.entries, entry.1 = anchor.1.1) ∧
      ∀ entry, ∀ member : entry ∈ cycle.entries,
        M.data.exactLayerClusterOfLine layer (cycle.entryLine M.data M.wellFormed entry member) =
          M.data.exactLayerClusterOfCAtom M.wellFormed layer anchor) ∧
    ∀ entry, ∀ _member : entry ∈ cycle.entries,
      M.data.incidence.atomKind entry.1 = .O →
      ∃ rest : List (M.data.incidence.Atom × M.data.incidence.BondEdge), ∃ nonempty : rest ≠ [],
        cycle.entries = (entry :: rest : List _) ∧
        (M.data.incidence.SerialAt entry.1 entry.2.1 (rest.getLast nonempty).2.1 ∨
          M.data.incidence.SerialAt entry.1 (rest.getLast nonempty).2.1 entry.2.1) := by
  have forest := hF.2.2.2.2.2.2.1.1 layer
  exact ⟨cycle.cluster_anchor M.data M.wellFormed forest,
    cycle.serial_at_O M.data M.wellFormed forest⟩

end Boltzmann.Molecule.LabeledMolecule
