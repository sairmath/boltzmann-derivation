module

public import Boltzmann.Molecule.Section10.ExactCycleSegmentCarriers
public import Boltzmann.Molecule.AllLineAtomPrefixParentAcyclic
public import Boltzmann.Molecule.Cutting.TreeCount
public import Mathlib.Combinatorics.SimpleGraph.Walk.Traversal

/-!
# Genuine layer cycles and the actual surviving raw forest

Paper page 93, Proposition 9.8, Part 3.  The previous cycle-reflection
endpoint excludes genuine original layer cycles avoiding deleted atoms.
Here the three clauses of the actual raw `NoBondCycle` predicate are
derived from that exclusion: simple-graph cycles are lifted with their
original bond identities; two distinct parallel bonds give a literal
two-entry cycle; loops contradict original parent acyclicity.

The surviving raw object is the existing all-line atom restriction.  Its
actual bonds decode to retained original internal bonds, while crossings
are free ends and unused lines retain their synthetic empty edge.  Only
this proved decoding is used.  No line-path or well-formedness statement
for an arbitrary selected set, connectivity, or path convexity is assumed.

-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualNoBondCycleExtraction

open MoleculeData

noncomputable section

attribute [local instance] Classical.propDecidable

private theorem closed_walk_darts_chain
    {V : Type*} {G : SimpleGraph V} {start : V}
    (walk : G.Walk start start) (nonempty : ¬ walk.Nil) :
    Cycle.Chain G.DartAdj (walk.darts : Cycle G.Dart) := by
  have dartsNonempty : walk.darts ≠ [] := SimpleGraph.Walk.darts_eq_nil.not.mpr nonempty
  rw [Cycle.chain_ne_nil _ dartsNonempty]
  apply walk.isChain_dartAdj_darts.cons_of_ne_nil dartsNonempty
  change (walk.darts.getLast dartsNonempty).snd = (walk.darts.head dartsNonempty).fst
  rw [SimpleGraph.Walk.getLast_darts_eq_lastDart,
    SimpleGraph.Walk.head_darts_eq_firstDart]
  rfl

/-- A simple-graph cyclic walk in one original selected layer yields a
genuine original atom/bond cycle. Distinct simple edges are assigned distinct
actual bonds by the existing original line-path incidence theorem. -/
theorem exists_exactLayerBondCycle_of_isCycle
    (data : MoleculeData) (hdata : data.WellFormed)
    (layer : AtomLayer data.layers.bounds) (selected : Finset data.incidence.Atom)
    (singleLayer : ∀ atom ∈ selected, data.layers.atomLayer atom = layer)
    {start : data.incidence.Atom} (walk : data.incidence.bondGraph.Walk start start)
    (isCycle : walk.IsCycle) (inside : ∀ atom ∈ walk.support, atom ∈ selected) :
    ∃ cycle : data.ExactLayerBondCycle layer, cycle.atomSet data ⊆ selected := by
  classical
  let name : data.incidence.bondGraph.Dart →
      data.incidence.Atom × data.incidence.BondEdge := fun dart =>
    (dart.fst, data.incidence.bondOfGraphEdge ⟨dart.edge, dart.edge_mem⟩)
  have atomsNodup : ((walk.darts.map name).map Prod.fst).Nodup := by
    rw [List.map_map]
    change (walk.darts.map (fun dart => dart.fst)).Nodup
    rw [walk.map_fst_darts]
    exact isCycle.nodup_dropLast_support
  have edgesNodup :
      (walk.darts.map (fun dart =>
        (⟨dart.edge, dart.edge_mem⟩ : data.incidence.bondGraph.edgeSet))).Nodup := by
    apply List.Nodup.of_map Subtype.val
    simpa only [List.map_map, Function.comp_def, SimpleGraph.Walk.edges] using
      isCycle.isTrail.edges_nodup
  have bondsNodup : ((walk.darts.map name).map Prod.snd).Nodup := by
    simpa only [List.map_map, Function.comp_def, name] using
      edgesNodup.map (data.incidence.bondOfGraphEdge_injective hdata.linePathWellFormed)
  have cyclic : Cycle.Chain
      (fun first second : data.incidence.Atom × data.incidence.BondEdge =>
        data.incidence.ParentVia first.2.1 first.1 second.1 ∨
          data.incidence.ParentVia first.2.1 second.1 first.1)
      ((walk.darts : Cycle data.incidence.bondGraph.Dart).map name) := by
    rw [Cycle.chain_map]
    apply Cycle.Chain.imp _ (closed_walk_darts_chain walk isCycle.not_nil)
    intro first second adjacent
    have carries := data.incidence.carriesPair_bondOfGraphEdge
      ⟨first.edge, first.edge_mem⟩ first.fst first.snd rfl
    change first.snd = second.fst at adjacent
    simpa only [name, adjacent, RawIncidence.BondBetween] using carries
  let cycle : data.ExactLayerBondCycle layer := {
    entries := (walk.darts.map name : List _)
    atomNodup := by
      simpa only [Cycle.map_coe, Cycle.nodup_coe_iff] using atomsNodup
    bondNodup := by
      simpa only [Cycle.map_coe, Cycle.nodup_coe_iff] using bondsNodup
    two_le := by
      simpa only [Cycle.length_coe, List.length_map, walk.length_darts] using
        (show 2 ≤ walk.length from le_trans (by decide) isCycle.three_le_length)
    inLayer := by
      intro entry member
      obtain ⟨dart, dartMember, nameEqual⟩ := List.mem_map.mp (Cycle.mem_coe_iff.mp member)
      rw [← nameEqual]
      exact singleLayer dart.fst (inside _ (walk.dart_fst_mem_support_of_mem_darts dartMember))
    connected := by simpa only [Cycle.map_coe] using cyclic }
  refine ⟨cycle, ?_⟩
  intro atom member
  obtain ⟨entry, entryMember, entryAtom⟩ := (cycle.mem_atomSet data atom).mp member
  have listed : entry ∈ walk.darts.map name := Cycle.mem_coe_iff.mp entryMember
  obtain ⟨dart, dartMember, nameEqual⟩ := List.mem_map.mp listed
  rw [← entryAtom, ← nameEqual]
  exact inside _ (walk.dart_fst_mem_support_of_mem_darts dartMember)

private theorem exists_exactLayerBondCycle_of_parallel
    (data : MoleculeData) (layer : AtomLayer data.layers.bounds)
    (selected : Finset data.incidence.Atom)
    (singleLayer : ∀ atom ∈ selected, data.layers.atomLayer atom = layer)
    (first second : data.incidence.Atom) (firstMem : first ∈ selected)
    (secondMem : second ∈ selected) (differentAtoms : first ≠ second)
    (edge other : data.incidence.Edge) (differentEdges : edge ≠ other)
    (firstBond : data.incidence.BondBetween edge first second)
    (secondBond : data.incidence.BondBetween other first second) :
    ∃ cycle : data.ExactLayerBondCycle layer, cycle.atomSet data ⊆ selected := by
  classical
  let e : data.incidence.BondEdge :=
    ⟨edge, data.incidence.edgeForm_eq_bond_of_bondBetween firstBond⟩
  let f : data.incidence.BondEdge :=
    ⟨other, data.incidence.edgeForm_eq_bond_of_bondBetween secondBond⟩
  have different : e ≠ f := fun equal => differentEdges (congrArg Subtype.val equal)
  let cycle : data.ExactLayerBondCycle layer := {
    entries := ([(first, e), (second, f)] : List _)
    atomNodup := by simp [differentAtoms]
    bondNodup := by simp [different]
    two_le := by simp
    inLayer := by
      intro entry member
      simp only [Cycle.mem_coe_iff, List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl
      · exact singleLayer first firstMem
      · exact singleLayer second secondMem
    connected := by
      rw [Cycle.chain_coe_cons]
      exact List.IsChain.cons_cons firstBond
        (List.IsChain.cons_cons (data.incidence.bondBetween_symm secondBond)
          (List.IsChain.singleton _)) }
  refine ⟨cycle, ?_⟩
  intro atom member
  obtain ⟨entry, entryMember, entryAtom⟩ := (cycle.mem_atomSet data atom).mp member
  have member' : entry = (first, e) ∨ entry = (second, f) := by
    simpa only [cycle, Cycle.mem_coe_iff, List.mem_cons, List.not_mem_nil, or_false] using entryMember
  rw [← entryAtom]
  rcases member' with rfl | rfl
  · exact firstMem
  · exact secondMem

private theorem named_bondBetween_decode
    (data : MoleculeData) (selected : AtomSubmolecule data)
    (edge : (data.allLineAtomPrefixRawIncidence selected).Edge)
    (first second : (data.allLineAtomPrefixRawIncidence selected).Atom)
    (between : (data.allLineAtomPrefixRawIncidence selected).BondBetween edge first second) :
    ∃ retained : RetainedSubmoleculeEdge data selected,
      data.allLineAtomPrefixEdgeEquivIdentity selected (.inl retained) = edge ∧
      data.incidence.BondBetween retained.1
        ((data.allLineAtomPrefixAtomEquivIdentity selected).symm first).1
        ((data.allLineAtomPrefixAtomEquivIdentity selected).symm second).1 := by
  have bond := (data.allLineAtomPrefixRawIncidence selected).edgeForm_eq_bond_of_bondBetween between
  obtain ⟨retained, decode, internal⟩ :=
    data.allLineAtomPrefixRawIncidence_bond_decode selected edge bond
  have edgeName : data.allLineAtomPrefixEdgeEquivIdentity selected (.inl retained) = edge :=
    (congrArg (data.allLineAtomPrefixEdgeEquivIdentity selected) decode).symm.trans
      ((data.allLineAtomPrefixEdgeEquivIdentity selected).apply_symm_apply edge)
  have incidence (atom : (data.allLineAtomPrefixRawIncidence selected).Atom) (side : Side)
      (atEdge : (data.allLineAtomPrefixRawIncidence selected).EdgeAtAtomOnSide atom side edge) :
      data.incidence.EdgeAtAtomOnSide
        ((data.allLineAtomPrefixAtomEquivIdentity selected).symm atom).1 side retained.1 := by
    apply (data.allLineAtomPrefixRawIncidence_edgeAtAtomOnSide_iff selected
      ((data.allLineAtomPrefixAtomEquivIdentity selected).symm atom) side retained).mp
    simpa only [Equiv.apply_symm_apply, edgeName] using atEdge
  refine ⟨retained, edgeName, ?_⟩
  rcases between with forward | backward
  · exact Or.inl ⟨internal.1, incidence _ _ forward.2.1, incidence _ _ forward.2.2⟩
  · exact Or.inr ⟨internal.1, incidence _ _ backward.2.1, incidence _ _ backward.2.2⟩

/-- Absence of a genuine original cycle on the surviving one-layer atoms
implies literal `NoBondCycle` for the actual raw restriction, including its
loop and parallel-bond clauses. No target particle-line certificate occurs. -/
theorem noBondCycle_of_no_exactLayerBondCycle
    (data : MoleculeData) (hdata : data.WellFormed)
    (layer : AtomLayer data.layers.bounds) (selected : AtomSubmolecule data)
    (singleLayer : ∀ atom ∈ selected, data.layers.atomLayer atom = layer)
    (noCycle : ∀ cycle : data.ExactLayerBondCycle layer, ¬ cycle.atomSet data ⊆ selected) :
    (data.allLineAtomPrefixRawIncidence selected).NoBondCycle := by
  classical
  let N := data.allLineAtomPrefixRawIncidence selected
  let names := data.allLineAtomPrefixAtomEquivIdentity selected
  let decode : N.Atom → data.incidence.Atom := fun atom => (names.symm atom).1
  have decodeInjective : Function.Injective decode := by
    intro first second equal
    exact names.symm.injective (Subtype.ext equal)
  let graphMap : N.bondGraph →g data.incidence.bondGraph := {
    toFun := decode
    map_rel' := by
      intro first second adjacent
      obtain ⟨different, edge, between⟩ := (N.bondGraph_adj_iff _ _).mp adjacent
      obtain ⟨retained, _name, original⟩ := named_bondBetween_decode data selected edge _ _ between
      exact (data.incidence.bondGraph_adj_iff _ _).mpr
        ⟨fun equal => different (decodeInjective equal), retained.1, original⟩ }
  have acyclic : N.bondGraph.IsAcyclic := by
    intro start walk isCycle
    have originalCycle : (walk.map graphMap).IsCycle := isCycle.map decodeInjective
    have inside : ∀ atom ∈ (walk.map graphMap).support, atom ∈ selected := by
      intro atom member
      rw [SimpleGraph.Walk.support_map] at member
      obtain ⟨source, _member, rfl⟩ := List.mem_map.mp member
      exact (names.symm source).2
    obtain ⟨cycle, subset⟩ := exists_exactLayerBondCycle_of_isCycle data hdata layer
      selected singleLayer (walk.map graphMap) originalCycle inside
    exact noCycle cycle subset
  have parentAcyclic : N.ParentAcyclic :=
    data.allLineAtomPrefixRawIncidence_parentAcyclic selected hdata.parentAcyclic
  refine ⟨acyclic, ?_, ?_⟩
  · intro edge atom loop
    rcases loop with forward | backward
    · exact parentAcyclic.parent_ne ⟨edge, forward⟩ rfl
    · exact parentAcyclic.parent_ne ⟨edge, backward⟩ rfl
  · intro edge other first second firstBond secondBond
    obtain ⟨retained, firstName, originalFirst⟩ :=
      named_bondBetween_decode data selected edge first second firstBond
    obtain ⟨retained', secondName, originalSecond⟩ :=
      named_bondBetween_decode data selected other first second secondBond
    by_cases equal : retained.1 = retained'.1
    · have namesEqual : retained = retained' := Subtype.ext equal
      exact firstName.symm.trans ((congrArg
        (fun original => data.allLineAtomPrefixEdgeEquivIdentity selected (.inl original))
        namesEqual).trans secondName)
    · have differentAtoms : decode first ≠ decode second := by
        rcases originalFirst with forward | backward
        · exact hdata.parentAcyclic.parent_ne ⟨retained.1, forward⟩
        · exact (hdata.parentAcyclic.parent_ne ⟨retained.1, backward⟩).symm
      obtain ⟨cycle, subset⟩ := exists_exactLayerBondCycle_of_parallel data layer selected
        singleLayer (decode first) (decode second) (names.symm first).2
        (names.symm second).2 differentAtoms retained.1 retained'.1 equal
        originalFirst originalSecond
      exact False.elim (noCycle cycle subset)

end

end Boltzmann.Molecule.ActualNoBondCycleExtraction
