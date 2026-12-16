module

public import Boltzmann.Molecule.Definition818ActualCutTreeFinalComponentOrder
public import Boltzmann.Molecule.Definition818ActualTerminalExecutionOrder

/-!
# Leaves of an actual cut tree, with their original atom sets

Locked source: arXiv:2408.07818v3, Definition 8.3 and Definition 8.16,
printed pages 68 and 74; Proposition 8.18, printed page 74.

An actual `CutTree` is a finite binary tree whose internal nodes are actual
general cuts.  Its leaves carry the molecules that the cutting sequence cuts
no further.  This file indexes those leaves, decodes every leaf atom to its
original atom through the existing output atom equivalences, and records the
free-before-fixed leaf order.  It is the carrier on which the legacy
`CutMolecule` skeleton of `Cutting/OperationSequence.lean` is compared with
the actual tree: the skeleton lists atom sets in `≺cut` order and drops
atom-free sides, while the actual tree keeps every leaf, including the
atom-free ones that carry isolated empty edges.

No measure, integral, mask or port statement is made here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualProfileCutTree.P818

open Classical ActualProfileCutTree ActualCutTreeFinalComponentOrder
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open ComponentRestrictionConstruction

noncomputable section

/-! ## Leaf indices -/

/-- The leaves of an actual cut tree, the free branch before the fixed one. -/
def LeafIndex {data : MoleculeData} {wf : data.WellFormed} : CutTree data wf → Type
  | .leaf _ _ => Unit
  | .cut _ free fixed => LeafIndex free ⊕ LeafIndex fixed

/-- The literal molecule data carried by a leaf. -/
def leafData {data : MoleculeData} {wf : data.WellFormed} :
    (tree : CutTree data wf) → LeafIndex tree → MoleculeData
  | .leaf data _ => fun _ => data
  | .cut _ free fixed => fun leaf =>
      match leaf with
      | Sum.inl leaf => leafData free leaf
      | Sum.inr leaf => leafData fixed leaf

/-- The well-formedness certificate carried by a leaf. -/
theorem leafWellFormed {data : MoleculeData} {wf : data.WellFormed} :
    (tree : CutTree data wf) → (leaf : LeafIndex tree) → (leafData tree leaf).WellFormed
  | .leaf _ wellFormed => fun _ => wellFormed
  | .cut _ free fixed => fun leaf =>
      match leaf with
      | Sum.inl leaf => leafWellFormed free leaf
      | Sum.inr leaf => leafWellFormed fixed leaf

instance leafIndexFintype {data : MoleculeData} {wf : data.WellFormed} :
    (tree : CutTree data wf) → Fintype (LeafIndex tree)
  | .leaf _ _ => inferInstanceAs (Fintype Unit)
  | .cut _ free fixed =>
      letI := leafIndexFintype free
      letI := leafIndexFintype fixed
      inferInstanceAs (Fintype (LeafIndex free ⊕ LeafIndex fixed))

/-- The leaves in the printed free-before-fixed order. -/
def leafList {data : MoleculeData} {wf : data.WellFormed} :
    (tree : CutTree data wf) → List (LeafIndex tree)
  | .leaf _ _ => [()]
  | .cut _ free fixed =>
      (leafList free).map Sum.inl ++ (leafList fixed).map Sum.inr

theorem mem_leafList {data : MoleculeData} {wf : data.WellFormed} :
    (tree : CutTree data wf) → (leaf : LeafIndex tree) → leaf ∈ leafList tree
  | .leaf _ _ => fun _ => List.mem_singleton.mpr rfl
  | .cut _ free fixed => fun leaf => by
      rcases leaf with leaf | leaf
      · show Sum.inl leaf ∈ (leafList free).map Sum.inl ++ (leafList fixed).map Sum.inr
        exact List.mem_append_left _ (List.mem_map_of_mem (mem_leafList free leaf))
      · show Sum.inr leaf ∈ (leafList free).map Sum.inl ++ (leafList fixed).map Sum.inr
        exact List.mem_append_right _ (List.mem_map_of_mem (mem_leafList fixed leaf))

theorem leafList_nodup {data : MoleculeData} {wf : data.WellFormed} :
    (tree : CutTree data wf) → (leafList tree).Nodup
  | .leaf _ _ => List.nodup_singleton _
  | .cut _ free fixed => by
      show ((leafList free).map Sum.inl ++ (leafList fixed).map Sum.inr).Nodup
      refine List.Nodup.append ?_ ?_ ?_
      · exact (leafList_nodup free).map Sum.inl_injective
      · exact (leafList_nodup fixed).map Sum.inr_injective
      · intro x hx hy
        simp only [List.mem_map] at hx hy
        obtain ⟨a, _, rfl⟩ := hx
        obtain ⟨b, _, hab⟩ := hy
        exact Sum.inr_ne_inl hab

/-! ## Decoding leaf atoms to original atoms -/

/-- Decode an atom of a leaf molecule to the original atom it names, through
the exact output atom equivalence at every cut on the path. -/
def leafAtom {data : MoleculeData} {wf : data.WellFormed} :
    (tree : CutTree data wf) → (leaf : LeafIndex tree) →
      (leafData tree leaf).incidence.Atom → data.incidence.Atom
  | .leaf _ _ => fun _ atom => atom
  | .cut selection free fixed => fun leaf =>
      match leaf with
      | Sum.inl leaf => fun atom =>
          (generalCutOutputAtomEquiv _ _ selection true (leafAtom free leaf atom)).val
      | Sum.inr leaf => fun atom =>
          (generalCutOutputAtomEquiv _ _ selection false (leafAtom fixed leaf atom)).val

theorem leafAtom_injective {data : MoleculeData} {wf : data.WellFormed} :
    (tree : CutTree data wf) → (leaf : LeafIndex tree) →
      Function.Injective (leafAtom tree leaf)
  | .leaf _ _ => fun _ _ _ h => h
  | .cut selection free fixed => fun leaf => by
      rcases leaf with leaf | leaf
      · intro a b h
        exact leafAtom_injective free leaf
          ((generalCutOutputAtomEquiv _ _ selection true).injective (Subtype.ext h))
      · intro a b h
        exact leafAtom_injective fixed leaf
          ((generalCutOutputAtomEquiv _ _ selection false).injective (Subtype.ext h))

/-- The original atoms carried by a leaf. -/
def leafAtoms {data : MoleculeData} {wf : data.WellFormed}
    (tree : CutTree data wf) (leaf : LeafIndex tree) : Finset data.incidence.Atom :=
  Finset.univ.map ⟨leafAtom tree leaf, leafAtom_injective tree leaf⟩

theorem mem_leafAtoms {data : MoleculeData} {wf : data.WellFormed}
    (tree : CutTree data wf) (leaf : LeafIndex tree) (atom : data.incidence.Atom) :
    atom ∈ leafAtoms tree leaf ↔ ∃ a, leafAtom tree leaf a = atom := by
  simp [leafAtoms]

section Cut

variable {data : MoleculeData} {wf : data.WellFormed}
  {selection : Finset data.incidence.Atom}
  {free : CutTree (generalCutOutputData data wf selection true)
    (generalCutOutputData_wellFormed data wf selection true)}
  {fixed : CutTree (generalCutOutputData data wf selection false)
    (generalCutOutputData_wellFormed data wf selection false)}

theorem leafAtom_inl (leaf : LeafIndex free) (atom : (leafData free leaf).incidence.Atom) :
    leafAtom (.cut selection free fixed) (Sum.inl leaf) atom =
      (generalCutOutputAtomEquiv data wf selection true (leafAtom free leaf atom)).val := rfl

theorem leafAtom_inr (leaf : LeafIndex fixed) (atom : (leafData fixed leaf).incidence.Atom) :
    leafAtom (.cut selection free fixed) (Sum.inr leaf) atom =
      (generalCutOutputAtomEquiv data wf selection false (leafAtom fixed leaf atom)).val := rfl

/-- The atoms of a free-side leaf lie in the selection of the cut above it. -/
theorem leafAtom_inl_mem (leaf : LeafIndex free) (atom : (leafData free leaf).incidence.Atom) :
    leafAtom (.cut selection free fixed) (Sum.inl leaf) atom ∈ selection := by
  rw [leafAtom_inl]
  have h := (generalCutOutputAtomEquiv data wf selection true (leafAtom free leaf atom)).property
  simpa using h

/-- The atoms of a fixed-side leaf lie outside the selection of the cut above it. -/
theorem leafAtom_inr_not_mem (leaf : LeafIndex fixed)
    (atom : (leafData fixed leaf).incidence.Atom) :
    leafAtom (.cut selection free fixed) (Sum.inr leaf) atom ∉ selection := by
  rw [leafAtom_inr]
  have h := (generalCutOutputAtomEquiv data wf selection false (leafAtom fixed leaf atom)).property
  simpa using h

theorem leafAtoms_inl (leaf : LeafIndex free) :
    leafAtoms (.cut selection free fixed) (Sum.inl leaf) =
      (leafAtoms free leaf).map
        ((generalCutOutputAtomEquiv data wf selection true).toEmbedding.trans
          (Function.Embedding.subtype _)) := by
  ext atom
  simp only [mem_leafAtoms, Finset.mem_map, Function.Embedding.trans_apply,
    Equiv.coe_toEmbedding, Function.Embedding.coe_subtype, leafAtom_inl]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨leafAtom free leaf a, ⟨a, rfl⟩, rfl⟩
  · rintro ⟨b, ⟨a, rfl⟩, rfl⟩
    exact ⟨a, rfl⟩

theorem leafAtoms_inr (leaf : LeafIndex fixed) :
    leafAtoms (.cut selection free fixed) (Sum.inr leaf) =
      (leafAtoms fixed leaf).map
        ((generalCutOutputAtomEquiv data wf selection false).toEmbedding.trans
          (Function.Embedding.subtype _)) := by
  ext atom
  simp only [mem_leafAtoms, Finset.mem_map, Function.Embedding.trans_apply,
    Equiv.coe_toEmbedding, Function.Embedding.coe_subtype, leafAtom_inr]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨leafAtom fixed leaf a, ⟨a, rfl⟩, rfl⟩
  · rintro ⟨b, ⟨a, rfl⟩, rfl⟩
    exact ⟨a, rfl⟩

theorem leafAtoms_inl_subset (leaf : LeafIndex free) :
    leafAtoms (.cut selection free fixed) (Sum.inl leaf) ⊆ selection := by
  intro atom hatom
  obtain ⟨a, rfl⟩ := (mem_leafAtoms _ _ atom).mp hatom
  exact leafAtom_inl_mem leaf a

theorem leafAtoms_inr_disjoint (leaf : LeafIndex fixed) :
    Disjoint (leafAtoms (.cut selection free fixed) (Sum.inr leaf)) selection := by
  rw [Finset.disjoint_left]
  intro atom hatom
  obtain ⟨a, rfl⟩ := (mem_leafAtoms _ _ atom).mp hatom
  exact leafAtom_inr_not_mem leaf a

end Cut

/-- Distinct leaves carry disjoint original atom sets. -/
theorem leafAtoms_pairwiseDisjoint {data : MoleculeData} {wf : data.WellFormed} :
    (tree : CutTree data wf) → (first second : LeafIndex tree) → first ≠ second →
      Disjoint (leafAtoms tree first) (leafAtoms tree second)
  | .leaf _ _ => fun first second hne => absurd (Subsingleton.elim (α := Unit) first second) hne
  | .cut selection free fixed => fun first second hne => by
      rcases first with a | a <;> rcases second with b | b
      · rw [leafAtoms_inl, leafAtoms_inl]
        exact (Finset.disjoint_map _).mpr
          (leafAtoms_pairwiseDisjoint free a b (fun h => hne (congrArg Sum.inl h)))
      · exact Finset.disjoint_of_subset_left (leafAtoms_inl_subset a)
          (leafAtoms_inr_disjoint b).symm
      · exact Finset.disjoint_of_subset_right (leafAtoms_inl_subset b)
          (leafAtoms_inr_disjoint a)
      · rw [leafAtoms_inr, leafAtoms_inr]
        exact (Finset.disjoint_map _).mpr
          (leafAtoms_pairwiseDisjoint fixed a b (fun h => hne (congrArg Sum.inr h)))

/-- Every original atom lies in some leaf. -/
theorem exists_leaf_of_atom {data : MoleculeData} {wf : data.WellFormed} :
    (tree : CutTree data wf) → (atom : data.incidence.Atom) →
      ∃ leaf : LeafIndex tree, atom ∈ leafAtoms tree leaf
  | .leaf _ _ => fun atom => ⟨(), (mem_leafAtoms _ _ atom).mpr ⟨atom, rfl⟩⟩
  | .cut selection free fixed => fun atom => by
      by_cases hsel : atom ∈ selection
      · obtain ⟨leaf, hleaf⟩ := exists_leaf_of_atom free
          ((generalCutOutputAtomEquiv data wf selection true).symm ⟨atom, by simpa using hsel⟩)
        refine ⟨Sum.inl leaf, ?_⟩
        rw [leafAtoms_inl, Finset.mem_map]
        exact ⟨_, hleaf, by simp⟩
      · obtain ⟨leaf, hleaf⟩ := exists_leaf_of_atom fixed
          ((generalCutOutputAtomEquiv data wf selection false).symm ⟨atom, by simpa using hsel⟩)
        refine ⟨Sum.inr leaf, ?_⟩
        rw [leafAtoms_inr, Finset.mem_map]
        exact ⟨_, hleaf, by simp⟩

theorem leafAtoms_biUnion_univ {data : MoleculeData} {wf : data.WellFormed}
    (tree : CutTree data wf) :
    (Finset.univ : Finset (LeafIndex tree)).biUnion (leafAtoms tree) = Finset.univ := by
  ext atom
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
  exact exists_leaf_of_atom tree atom

/-! ## Terminal components and their leaves -/

/-- The leaf carrying a terminal component. -/
def terminalLeaf {data : MoleculeData} {wf : data.WellFormed} :
    (tree : CutTree data wf) → TerminalComponent tree → LeafIndex tree
  | .leaf _ _ => fun _ => ()
  | .cut _ free fixed => fun terminal =>
      match terminal with
      | Sum.inl terminal => Sum.inl (terminalLeaf free terminal)
      | Sum.inr terminal => Sum.inr (terminalLeaf fixed terminal)

/-- A terminal component is literally a complete component of its leaf. -/
def terminalComponentOfLeaf {data : MoleculeData} {wf : data.WellFormed} :
    (tree : CutTree data wf) → (terminal : TerminalComponent tree) →
      (leafData tree (terminalLeaf tree terminal)).incidence.MoleculeComponent
  | .leaf _ _ => fun component => component
  | .cut _ free fixed => fun terminal =>
      match terminal with
      | Sum.inl terminal => terminalComponentOfLeaf free terminal
      | Sum.inr terminal => terminalComponentOfLeaf fixed terminal

/-- The terminal data is the canonical singleton restriction of its leaf. -/
theorem terminalData_eq_leaf {data : MoleculeData} {wf : data.WellFormed} :
    (tree : CutTree data wf) → (terminal : TerminalComponent tree) →
      terminalData tree terminal =
        componentRestrictionData
          (leafData tree (terminalLeaf tree terminal))
          (leafWellFormed tree (terminalLeaf tree terminal))
          {terminalComponentOfLeaf tree terminal}
  | .leaf _ _ => fun _ => rfl
  | .cut _ free fixed => fun terminal => by
      rcases terminal with terminal | terminal
      · exact terminalData_eq_leaf free terminal
      · exact terminalData_eq_leaf fixed terminal

end

end Boltzmann.Molecule.ActualProfileCutTree.P818
