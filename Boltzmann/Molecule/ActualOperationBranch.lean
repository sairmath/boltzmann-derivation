module

public import Boltzmann.Molecule.ActualOperationGraft
public import Boltzmann.Molecule.ActualSplittingOperationTree
public import Boltzmann.Molecule.DisjointUnionComponents
public import Boltzmann.Molecule.ActualTreeConsumedMasks

/-!
# legal operation-tree branches as actual cut trees

Definition 8.10 and the proof of Proposition 8.18 (arXiv:2408.07818v3,
printed pp. 70–74).  A legal branch of an `OperationTree` (the legacy
skeleton of `OperationSequence.lean`) performs its cuts in order on the
legacy molecule; grafting the same cuts in the same order onto the untouched
actual `CutTree` produces the actual tree of the branch.

1. `Branch.toCutTree` is the actual tree of a branch, obtained by folding
   `graftAt` over `Branch.cutList`.  For a legal branch the ordered
   atom-nonempty leaf blocks of that tree are exactly the atom sets of the
   components of the legacy final molecule, in the legacy `≺cut` order.
2. The terminal components of the actual tree refine the blocks: every
   terminal component decodes to a set of original atoms, distinct terminal
   components have disjoint atom sets, and every leaf block is the disjoint
   union of the atom sets of its terminal components.  Atom-free terminal
   components (isolated empty edges, which the legacy `optional` forgets)
   remain terminal components of the actual tree with empty atom set.
3. The actual terminal order `terminalEquivFin` is compatible with the block
   order: terminal components of earlier blocks have smaller ranks.
4. The original consumed mask of the grafted tree is the mask of the tree
   before the graft together with the mask consumed by the new cut, lifted
   through the exact leaf decoders.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualProfileCutTree.P818

open Classical ActualProfileCutTree ActualCutTreeFinalComponentOrder
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open ComponentRestrictionConstruction
open ActualTreeConsumedMasks ActualMaskedBranchRemainder
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open MoleculeData.GeneralCutOutputFactors MoleculeData.GeneralCutOutputCarriers
open RawIncidence RawIncidence.OperationTree RawIncidence.OperationTree.P818

noncomputable section

variable {V : Type}

/-! ## 1. Legal cut lists and the actual tree of a branch -/

/-- The cuts of a list are legal, in order, on the legacy molecule. -/
def LegalCutList {M : RawIncidence} : M.CutMolecule → List (ℕ × Finset M.Atom) → Prop
  | _, [] => True
  | mol, ia :: rest => mol.LegalCut ia.1 ia.2 ∧ LegalCutList (mol.cutAt ia.1 ia.2) rest

/-- A legal branch has a legal cut list from its starting molecule. -/
theorem legalCutList_of_legal {M : RawIncidence} :
    ∀ {t : OperationTree M V} (b : Branch t) (s : State M V), b.Legal s →
      LegalCutList s.molecule (Branch.cutList b)
  | _, Branch.leaf, _, _ => trivial
  | OperationTree.cut _ _ _, Branch.cut b, s, h =>
      ⟨h.1, legalCutList_of_legal b ⟨s.molecule.cutAt _ _, s.restriction⟩ h.2⟩
  | OperationTree.split _ cases _, Branch.split j b, s, h =>
      legalCutList_of_legal b ⟨s.molecule, s.restriction ∩ cases j⟩ h.2

/-- Graft a list of cuts onto an actual tree, in order. -/
def graftFold {data : MoleculeData} {wf : data.WellFormed} (tree : CutTree data wf)
    (L : List (ℕ × Finset data.incidence.Atom)) : CutTree data wf :=
  L.foldl (fun tree ia => graftAt tree ia.1 ia.2) tree

/-- **Legal cut lists graft correspondingly.** -/
theorem corresponds_graftFold {data : MoleculeData} {wf : data.WellFormed} :
    ∀ (L : List (ℕ × Finset data.incidence.Atom)) (tree : CutTree data wf)
      (mol : data.incidence.CutMolecule), Corresponds tree mol → LegalCutList mol L →
      Corresponds (graftFold tree L)
        (L.foldl (fun (mol : data.incidence.CutMolecule) (ia : ℕ × Finset data.incidence.Atom) =>
          CutMolecule.cutAt mol ia.1 ia.2) mol)
  | [], _, _, h, _ => h
  | ia :: rest, tree, mol, h, hlegal =>
      corresponds_graftFold rest (graftAt tree ia.1 ia.2) (mol.cutAt ia.1 ia.2)
        (corresponds_graftAt h hlegal.1) hlegal.2

/-- The actual cut tree of a branch: its cuts grafted, in order, onto the
untouched tree of the molecule. -/
def Branch.toCutTree {data : MoleculeData} (wf : data.WellFormed)
    {t : OperationTree data.incidence V} (b : Branch t) : CutTree data wf :=
  graftFold (.leaf data wf) (Branch.cutList b)

/-- **The actual tree of a legal branch corresponds to its legacy run.**
The ordered atom-nonempty leaf blocks of `b.toCutTree` are the atom sets of
the components of `(b.run initialState).molecule`, in order. -/
theorem corresponds_toCutTree {data : MoleculeData} (wf : data.WellFormed)
    {t : OperationTree data.incidence V} (b : Branch t)
    (hne : (Finset.univ : Finset data.incidence.Atom) ≠ ∅)
    (hlegal : b.Legal (initialState data.incidence V)) :
    Corresponds (Branch.toCutTree wf b)
      (Branch.run b (initialState data.incidence V)).molecule := by
  rw [Branch.run_molecule]
  exact corresponds_graftFold _ _ _ (corresponds_leaf hne)
    (legalCutList_of_legal b (initialState data.incidence V) hlegal)

/-! ## 2. Terminal components refine the blocks -/

/-- Decode an atom of a terminal component to the atom of its leaf molecule. -/
def terminalLeafAtom {data : MoleculeData} {wf : data.WellFormed} :
    (tree : CutTree data wf) → (terminal : TerminalComponent tree) →
      (terminalData tree terminal).incidence.Atom →
        (leafData tree (terminalLeaf tree terminal)).incidence.Atom
  | .leaf data _ => fun component atom =>
      ((componentRestrictionAtomNaming data {component}).symm atom).val
  | .cut _ free fixed => fun terminal =>
      match terminal with
      | Sum.inl terminal => terminalLeafAtom free terminal
      | Sum.inr terminal => terminalLeafAtom fixed terminal

theorem terminalLeafAtom_injective {data : MoleculeData} {wf : data.WellFormed} :
    (tree : CutTree data wf) → (terminal : TerminalComponent tree) →
      Function.Injective (terminalLeafAtom tree terminal)
  | .leaf data _ => fun component a b h =>
      (componentRestrictionAtomNaming data {component}).symm.injective (Subtype.ext h)
  | .cut _ free fixed => fun terminal => by
      rcases terminal with terminal | terminal
      · exact terminalLeafAtom_injective free terminal
      · exact terminalLeafAtom_injective fixed terminal

/-- A terminal component's atoms, read in its leaf molecule, are exactly the
atoms of the complete component it restricts to. -/
theorem mem_range_terminalLeafAtom {data : MoleculeData} {wf : data.WellFormed} :
    (tree : CutTree data wf) → (terminal : TerminalComponent tree) →
      (atom : (leafData tree (terminalLeaf tree terminal)).incidence.Atom) →
      ((∃ a, terminalLeafAtom tree terminal a = atom) ↔
        atom ∈ (leafData tree (terminalLeaf tree terminal)).incidence.moleculeComponentAtoms
          (terminalComponentOfLeaf tree terminal))
  | .leaf data _ => fun component atom => by
      constructor
      · rintro ⟨a, rfl⟩
        obtain ⟨edge, side, hedge, hat⟩ :=
          (MoleculeData.mem_atomsInMoleculeComponents_iff data {component} _).mp
            ((componentRestrictionAtomNaming data {component}).symm a).property
        exact (RawIncidence.mem_moleculeComponentAtoms data.incidence component _).mpr
          ⟨edge, side, Finset.mem_singleton.mp hedge, hat⟩
      · intro hmem
        obtain ⟨edge, side, hedge, hat⟩ :=
          (RawIncidence.mem_moleculeComponentAtoms data.incidence component atom).mp hmem
        have hin : atom ∈ data.atomsInMoleculeComponents {component} :=
          (MoleculeData.mem_atomsInMoleculeComponents_iff data {component} atom).mpr
            (Exists.intro edge (Exists.intro side ⟨Finset.mem_singleton.mpr hedge, hat⟩))
        exact ⟨componentRestrictionAtomNaming data {component} ⟨atom, hin⟩,
          congrArg Subtype.val
            ((componentRestrictionAtomNaming data {component}).symm_apply_apply ⟨atom, hin⟩)⟩
  | .cut _ free fixed => fun terminal atom => by
      rcases terminal with terminal | terminal
      · exact mem_range_terminalLeafAtom free terminal atom
      · exact mem_range_terminalLeafAtom fixed terminal atom

/-- Decode an atom of a terminal component to the original atom it names. -/
def terminalAtom {data : MoleculeData} {wf : data.WellFormed} (tree : CutTree data wf)
    (terminal : TerminalComponent tree) (atom : (terminalData tree terminal).incidence.Atom) :
    data.incidence.Atom :=
  leafAtom tree (terminalLeaf tree terminal) (terminalLeafAtom tree terminal atom)

theorem terminalAtom_injective {data : MoleculeData} {wf : data.WellFormed}
    (tree : CutTree data wf) (terminal : TerminalComponent tree) :
    Function.Injective (terminalAtom tree terminal) :=
  (leafAtom_injective tree _).comp (terminalLeafAtom_injective tree terminal)

/-- The original atoms of a terminal component. -/
def terminalAtoms {data : MoleculeData} {wf : data.WellFormed} (tree : CutTree data wf)
    (terminal : TerminalComponent tree) : Finset data.incidence.Atom :=
  Finset.univ.map ⟨terminalAtom tree terminal, terminalAtom_injective tree terminal⟩

theorem mem_terminalAtoms {data : MoleculeData} {wf : data.WellFormed} (tree : CutTree data wf)
    (terminal : TerminalComponent tree) (atom : data.incidence.Atom) :
    atom ∈ terminalAtoms tree terminal ↔
      ∃ a ∈ (leafData tree (terminalLeaf tree terminal)).incidence.moleculeComponentAtoms
        (terminalComponentOfLeaf tree terminal),
        leafAtom tree (terminalLeaf tree terminal) a = atom := by
  simp only [terminalAtoms, Finset.mem_map, Finset.mem_univ, true_and,
    Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨terminalLeafAtom tree terminal x,
      (mem_range_terminalLeafAtom tree terminal _).mp ⟨x, rfl⟩, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨x, rfl⟩ := (mem_range_terminalLeafAtom tree terminal a).mpr ha
    exact ⟨x, rfl⟩

/-- Every terminal component's atoms lie in its leaf's block. -/
theorem terminalAtoms_subset_leafAtoms {data : MoleculeData} {wf : data.WellFormed}
    (tree : CutTree data wf) (terminal : TerminalComponent tree) :
    terminalAtoms tree terminal ⊆ leafAtoms tree (terminalLeaf tree terminal) := by
  intro atom hatom
  obtain ⟨a, -, rfl⟩ := (mem_terminalAtoms tree terminal atom).mp hatom
  exact (mem_leafAtoms tree _ _).mpr ⟨a, rfl⟩

/-- Two complete components sharing an atom coincide. -/
theorem moleculeComponent_eq_of_mem_atoms (M : RawIncidence) (hbottom : M.AtomsHaveTwoBottomPorts)
    {first second : M.MoleculeComponent} {atom : M.Atom}
    (hfirst : atom ∈ M.moleculeComponentAtoms first)
    (hsecond : atom ∈ M.moleculeComponentAtoms second) : first = second := by
  rw [RawIncidence.mem_moleculeComponentAtoms] at hfirst hsecond
  obtain ⟨edge₁, side₁, h₁, hat₁⟩ := hfirst
  obtain ⟨edge₂, side₂, h₂, hat₂⟩ := hsecond
  rw [← h₁, ← h₂,
    M.moleculeComponentOfEdge_eq_componentOfAtom_of_incidence hbottom atom side₁ edge₁ hat₁,
    M.moleculeComponentOfEdge_eq_componentOfAtom_of_incidence hbottom atom side₂ edge₂ hat₂]

/-- Every atom lies in the atoms of its canonical complete component. -/
theorem mem_moleculeComponentAtoms_componentOfAtom (M : RawIncidence)
    (hbottom : M.AtomsHaveTwoBottomPorts) (atom : M.Atom) :
    atom ∈ M.moleculeComponentAtoms (M.moleculeComponentOfAtom hbottom atom) := by
  rw [RawIncidence.mem_moleculeComponentAtoms]
  exact ⟨M.portEdge (M.bottomPortPair hbottom atom).first, .bottom, rfl,
    edgeAtAtomOnBottom_portEdge (M.bottomPortPair hbottom atom).first_mem⟩

section Cut

variable {data : MoleculeData} {wf : data.WellFormed} (selection : Finset data.incidence.Atom)
  (free : CutTree (generalCutOutputData data wf selection true)
    (generalCutOutputData_wellFormed data wf selection true))
  (fixed : CutTree (generalCutOutputData data wf selection false)
    (generalCutOutputData_wellFormed data wf selection false))

theorem terminalAtom_inl (terminal : TerminalComponent free)
    (atom : (terminalData free terminal).incidence.Atom) :
    terminalAtom (.cut selection free fixed) (Sum.inl terminal) atom =
      outputAtomEmbedding data wf selection true (terminalAtom free terminal atom) := rfl

theorem terminalAtom_inr (terminal : TerminalComponent fixed)
    (atom : (terminalData fixed terminal).incidence.Atom) :
    terminalAtom (.cut selection free fixed) (Sum.inr terminal) atom =
      outputAtomEmbedding data wf selection false (terminalAtom fixed terminal atom) := rfl

theorem terminalAtoms_inl (terminal : TerminalComponent free) :
    terminalAtoms (.cut selection free fixed) (Sum.inl terminal) =
      (terminalAtoms free terminal).map (outputAtomEmbedding data wf selection true) := by
  ext atom
  simp only [terminalAtoms, Finset.mem_map, Finset.mem_univ, true_and,
    Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨terminalAtom free terminal x, ⟨x, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨x, rfl⟩

theorem terminalAtoms_inr (terminal : TerminalComponent fixed) :
    terminalAtoms (.cut selection free fixed) (Sum.inr terminal) =
      (terminalAtoms fixed terminal).map (outputAtomEmbedding data wf selection false) := by
  ext atom
  simp only [terminalAtoms, Finset.mem_map, Finset.mem_univ, true_and,
    Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨terminalAtom fixed terminal x, ⟨x, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨x, rfl⟩

end Cut

/-- **Distinct terminal components have disjoint original atom sets.** -/
theorem terminalAtoms_disjoint {data : MoleculeData} {wf : data.WellFormed} :
    (tree : CutTree data wf) → (first second : TerminalComponent tree) → first ≠ second →
      Disjoint (terminalAtoms tree first) (terminalAtoms tree second)
  | .leaf data wellFormed => fun first second hne => by
      rw [Finset.disjoint_left]
      intro atom hfirst hsecond
      obtain ⟨a, ha, rfl⟩ := (mem_terminalAtoms _ first atom).mp hfirst
      obtain ⟨b, hb, hab⟩ := (mem_terminalAtoms _ second _).mp hsecond
      have hab' : b = a := leafAtom_injective (.leaf data wellFormed) _ hab
      subst hab'
      exact hne (moleculeComponent_eq_of_mem_atoms _ wellFormed.atomsHaveTwoBottomPorts ha hb)
  | .cut selection free fixed => fun first second hne => by
      rcases first with first | first <;> rcases second with second | second
      · rw [terminalAtoms_inl, terminalAtoms_inl]
        exact Finset.disjoint_map _ |>.mpr
          (terminalAtoms_disjoint free first second fun h => hne (congrArg Sum.inl h))
      · rw [terminalAtoms_inl, terminalAtoms_inr, Finset.disjoint_left]
        rintro atom h₁ h₂
        obtain ⟨x, -, rfl⟩ := Finset.mem_map.mp h₁
        obtain ⟨y, -, hxy⟩ := Finset.mem_map.mp h₂
        have hx := (outputAtomEmbedding_mem_iff data wf selection true _).mp ⟨x, rfl⟩
        have hy := (outputAtomEmbedding_mem_iff data wf selection false _).mp ⟨y, hxy⟩
        simp only [decide_eq_true_eq] at hx
        simp only [decide_eq_false_iff_not] at hy
        exact hy hx
      · rw [terminalAtoms_inr, terminalAtoms_inl, Finset.disjoint_left]
        rintro atom h₁ h₂
        obtain ⟨x, -, rfl⟩ := Finset.mem_map.mp h₁
        obtain ⟨y, -, hxy⟩ := Finset.mem_map.mp h₂
        have hx := (outputAtomEmbedding_mem_iff data wf selection false _).mp ⟨x, rfl⟩
        have hy := (outputAtomEmbedding_mem_iff data wf selection true _).mp ⟨y, hxy⟩
        simp only [decide_eq_false_iff_not] at hx
        simp only [decide_eq_true_eq] at hy
        exact hx hy
      · rw [terminalAtoms_inr, terminalAtoms_inr]
        exact Finset.disjoint_map _ |>.mpr
          (terminalAtoms_disjoint fixed first second fun h => hne (congrArg Sum.inr h))

/-- **Every leaf block is covered by its terminal components.** -/
theorem mem_leafAtoms_iff_terminal {data : MoleculeData} {wf : data.WellFormed} :
    (tree : CutTree data wf) → (leaf : LeafIndex tree) → (atom : data.incidence.Atom) →
      (atom ∈ leafAtoms tree leaf ↔
        ∃ terminal : TerminalComponent tree,
          terminalLeaf tree terminal = leaf ∧ atom ∈ terminalAtoms tree terminal)
  | .leaf data wellFormed => fun leaf atom => by
      constructor
      · intro _
        refine ⟨data.incidence.moleculeComponentOfAtom wellFormed.atomsHaveTwoBottomPorts atom,
          Subsingleton.elim (α := Unit) _ _, ?_⟩
        rw [mem_terminalAtoms]
        exact ⟨atom, mem_moleculeComponentAtoms_componentOfAtom _ _ atom, rfl⟩
      · intro _
        rw [leafAtoms_leaf]
        exact Finset.mem_univ atom
  | .cut selection free fixed => fun leaf atom => by
      rcases leaf with leaf | leaf
      · rw [leafAtoms_inl, Finset.mem_map]
        constructor
        · rintro ⟨a, ha, rfl⟩
          obtain ⟨terminal, hterminal, hmem⟩ := (mem_leafAtoms_iff_terminal free leaf a).mp ha
          refine ⟨Sum.inl terminal, congrArg Sum.inl hterminal, ?_⟩
          rw [terminalAtoms_inl, Finset.mem_map]
          exact ⟨a, hmem, rfl⟩
        · rintro ⟨terminal, hterminal, hmem⟩
          rcases terminal with terminal | terminal
          · rw [terminalAtoms_inl, Finset.mem_map] at hmem
            obtain ⟨a, ha, rfl⟩ := hmem
            refine ⟨a, ?_, rfl⟩
            exact (mem_leafAtoms_iff_terminal free leaf a).mpr
              ⟨terminal, Sum.inl_injective hterminal, ha⟩
          · exact absurd hterminal Sum.inr_ne_inl
      · rw [leafAtoms_inr, Finset.mem_map]
        constructor
        · rintro ⟨a, ha, rfl⟩
          obtain ⟨terminal, hterminal, hmem⟩ := (mem_leafAtoms_iff_terminal fixed leaf a).mp ha
          refine ⟨Sum.inr terminal, congrArg Sum.inr hterminal, ?_⟩
          rw [terminalAtoms_inr, Finset.mem_map]
          exact ⟨a, hmem, rfl⟩
        · rintro ⟨terminal, hterminal, hmem⟩
          rcases terminal with terminal | terminal
          · exact absurd hterminal Sum.inl_ne_inr
          · rw [terminalAtoms_inr, Finset.mem_map] at hmem
            obtain ⟨a, ha, rfl⟩ := hmem
            refine ⟨a, ?_, rfl⟩
            exact (mem_leafAtoms_iff_terminal fixed leaf a).mpr
              ⟨terminal, Sum.inr_injective hterminal, ha⟩

/-- **A leaf block is the disjoint union of its terminal components' atoms.**
Atom-free terminal components contribute the empty set and remain terminal
components of the actual tree. -/
theorem leafAtoms_eq_biUnion_terminalAtoms {data : MoleculeData} {wf : data.WellFormed}
    (tree : CutTree data wf) (leaf : LeafIndex tree) :
    leafAtoms tree leaf =
      (Finset.univ.filter fun terminal => terminalLeaf tree terminal = leaf).biUnion
        (terminalAtoms tree) := by
  ext atom
  rw [mem_leafAtoms_iff_terminal, Finset.mem_biUnion]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

/-! ## 3. Terminal order refines block order -/

/-- The rank of a leaf in the printed free-before-fixed order. -/
def leafRank {data : MoleculeData} {wf : data.WellFormed} :
    (tree : CutTree data wf) → LeafIndex tree → ℕ
  | .leaf _ _ => fun _ => 0
  | .cut _ free fixed => fun leaf =>
      match leaf with
      | Sum.inl leaf => leafRank free leaf
      | Sum.inr leaf => (leafList free).length + leafRank fixed leaf

theorem leafRank_lt_length {data : MoleculeData} {wf : data.WellFormed} :
    (tree : CutTree data wf) → (leaf : LeafIndex tree) → leafRank tree leaf < (leafList tree).length
  | .leaf _ _ => fun _ => Nat.zero_lt_one
  | .cut _ free fixed => fun leaf => by
      rcases leaf with leaf | leaf
      · show leafRank free leaf <
          ((leafList free).map Sum.inl ++ (leafList fixed).map Sum.inr).length
        rw [List.length_append, List.length_map, List.length_map]
        exact lt_of_lt_of_le (leafRank_lt_length free leaf) (Nat.le_add_right _ _)
      · show (leafList free).length + leafRank fixed leaf <
          ((leafList free).map Sum.inl ++ (leafList fixed).map Sum.inr).length
        rw [List.length_append, List.length_map, List.length_map]
        exact Nat.add_lt_add_left (leafRank_lt_length fixed leaf) _

theorem getElem?_map_inl_append {α β : Type*} (L₁ : List α) (L₂ : List β) {i : ℕ} {a : α}
    (h : L₁[i]? = some a) :
    (L₁.map Sum.inl ++ L₂.map Sum.inr)[i]? = some (Sum.inl a) := by
  rw [List.getElem?_append_left (by simpa using (List.getElem?_eq_some_iff.mp h).1),
    List.getElem?_map, h]
  rfl

theorem getElem?_map_inr_append {α β : Type*} (L₁ : List α) (L₂ : List β) {i : ℕ} {b : β}
    (h : L₂[i]? = some b) :
    (L₁.map Sum.inl ++ L₂.map Sum.inr)[L₁.length + i]? = some (Sum.inr b) := by
  rw [List.getElem?_append_right (by simp), List.length_map, Nat.add_sub_cancel_left,
    List.getElem?_map, h]
  rfl

/-- The printed leaf list lists every leaf at its rank. -/
theorem leafList_getElem?_leafRank {data : MoleculeData} {wf : data.WellFormed} :
    (tree : CutTree data wf) → (leaf : LeafIndex tree) →
      (leafList tree)[leafRank tree leaf]? = some leaf
  | .leaf _ _ => fun _ => rfl
  | .cut _ free fixed => fun leaf => by
      rcases leaf with leaf | leaf
      · exact getElem?_map_inl_append _ _ (leafList_getElem?_leafRank free leaf)
      · exact getElem?_map_inr_append _ _ (leafList_getElem?_leafRank fixed leaf)

theorem optionalAtoms_length_le {α : Type*} [DecidableEq α] (S : Finset α) :
    (optionalAtoms S).length ≤ 1 := by
  unfold optionalAtoms
  split <;> simp

theorem blocks_length_cut {data : MoleculeData} {wf : data.WellFormed}
    (selection : Finset data.incidence.Atom)
    (free : CutTree (generalCutOutputData data wf selection true)
      (generalCutOutputData_wellFormed data wf selection true))
    (fixed : CutTree (generalCutOutputData data wf selection false)
      (generalCutOutputData_wellFormed data wf selection false)) :
    (blocks (.cut selection free fixed)).length = (blocks free).length + (blocks fixed).length := by
  show ((blocks free).map (Finset.map (outputAtomEmbedding _ _ selection true)) ++
    (blocks fixed).map (Finset.map (outputAtomEmbedding _ _ selection false))).length = _
  rw [List.length_append, List.length_map, List.length_map]

/-- The leaf carrying the `k`-th atom-nonempty block. -/
def blockLeaf {data : MoleculeData} {wf : data.WellFormed} :
    (tree : CutTree data wf) → (k : ℕ) → k < (blocks tree).length → LeafIndex tree
  | .leaf _ _ => fun _ _ => ()
  | .cut selection free fixed => fun k hk =>
      if h : k < (blocks free).length then Sum.inl (blockLeaf free k h)
      else Sum.inr (blockLeaf fixed (k - (blocks free).length) (by
        rw [blocks_length_cut selection free fixed] at hk
        omega))

/-- The `k`-th block is the atom set of its leaf. -/
theorem blocks_getElem?_blockLeaf {data : MoleculeData} {wf : data.WellFormed} :
    (tree : CutTree data wf) → (k : ℕ) → (hk : k < (blocks tree).length) →
      (blocks tree)[k]? = some (leafAtoms tree (blockLeaf tree k hk))
  | .leaf data wf => fun k hk => by
      by_cases hne : (Finset.univ : Finset data.incidence.Atom) = ∅
      · exfalso
        have : (blocks (.leaf data wf)).length = 0 := by
          show (optionalAtoms Finset.univ).length = 0
          rw [optionalAtoms_of_eq hne]
          rfl
        omega
      · have hk0 : k = 0 := by
          have : (blocks (.leaf data wf)).length = 1 := by
            show (optionalAtoms Finset.univ).length = 1
            rw [optionalAtoms_of_ne hne]
            rfl
          omega
        subst hk0
        show (optionalAtoms Finset.univ)[0]? = some (leafAtoms (.leaf data wf) ())
        rw [optionalAtoms_of_ne hne, leafAtoms_leaf]
        rfl
  | .cut selection free fixed => fun k hk => by
      by_cases hfree : k < (blocks free).length
      · have hleaf : blockLeaf (.cut selection free fixed) k hk = Sum.inl (blockLeaf free k hfree) := by
          simp only [blockLeaf, dite_eq_left hfree]
        rw [hleaf, leafAtoms_inl]
        show ((blocks free).map (Finset.map (outputAtomEmbedding _ _ selection true)) ++
          (blocks fixed).map (Finset.map (outputAtomEmbedding _ _ selection false)))[k]? = _
        rw [List.getElem?_append_left (by simpa using hfree), List.getElem?_map,
          blocks_getElem?_blockLeaf free k hfree]
        rfl
      · have hfixed : k - (blocks free).length < (blocks fixed).length := by
          rw [blocks_length_cut selection free fixed] at hk
          omega
        have hleaf : blockLeaf (.cut selection free fixed) k hk =
            Sum.inr (blockLeaf fixed (k - (blocks free).length) hfixed) := by
          simp only [blockLeaf, dite_eq_right hfree]
        rw [hleaf, leafAtoms_inr]
        show ((blocks free).map (Finset.map (outputAtomEmbedding _ _ selection true)) ++
          (blocks fixed).map (Finset.map (outputAtomEmbedding _ _ selection false)))[k]? = _
        rw [List.getElem?_append_right (by simpa using not_lt.mp hfree), List.length_map,
          List.getElem?_map, blocks_getElem?_blockLeaf fixed _ hfixed]
        rfl

/-- Earlier blocks sit on leaves of smaller rank. -/
theorem leafRank_blockLeaf_lt {data : MoleculeData} {wf : data.WellFormed} :
    (tree : CutTree data wf) → (k k' : ℕ) → (hk : k < (blocks tree).length) →
      (hk' : k' < (blocks tree).length) → k < k' →
      leafRank tree (blockLeaf tree k hk) < leafRank tree (blockLeaf tree k' hk')
  | .leaf data wf => fun k k' hk hk' hlt => by
      exfalso
      have h1 : (blocks (CutTree.leaf data wf)).length ≤ 1 := by
        show (optionalAtoms (Finset.univ : Finset data.incidence.Atom)).length ≤ 1
        exact optionalAtoms_length_le _
      omega
  | .cut selection free fixed => fun k k' hk hk' hlt => by
      by_cases h : k < (blocks free).length <;> by_cases h' : k' < (blocks free).length
      · have hleaf : blockLeaf (.cut selection free fixed) k hk = Sum.inl (blockLeaf free k h) := by
          simp only [blockLeaf, dite_eq_left h]
        have hleaf' : blockLeaf (.cut selection free fixed) k' hk' =
            Sum.inl (blockLeaf free k' h') := by
          simp only [blockLeaf, dite_eq_left h']
        rw [hleaf, hleaf']
        exact leafRank_blockLeaf_lt free k k' h h' hlt
      · have hleaf : blockLeaf (.cut selection free fixed) k hk = Sum.inl (blockLeaf free k h) := by
          simp only [blockLeaf, dite_eq_left h]
        have hfixed : k' - (blocks free).length < (blocks fixed).length := by
          rw [blocks_length_cut selection free fixed] at hk'
          omega
        have hleaf' : blockLeaf (.cut selection free fixed) k' hk' =
            Sum.inr (blockLeaf fixed (k' - (blocks free).length) hfixed) := by
          simp only [blockLeaf, dite_eq_right h']
        rw [hleaf, hleaf']
        show leafRank free _ < (leafList free).length + leafRank fixed _
        exact lt_of_lt_of_le (leafRank_lt_length free _) (Nat.le_add_right _ _)
      · omega
      · have hfixed : k - (blocks free).length < (blocks fixed).length := by
          rw [blocks_length_cut selection free fixed] at hk
          omega
        have hfixed' : k' - (blocks free).length < (blocks fixed).length := by
          rw [blocks_length_cut selection free fixed] at hk'
          omega
        have hleaf : blockLeaf (.cut selection free fixed) k hk =
            Sum.inr (blockLeaf fixed (k - (blocks free).length) hfixed) := by
          simp only [blockLeaf, dite_eq_right h]
        have hleaf' : blockLeaf (.cut selection free fixed) k' hk' =
            Sum.inr (blockLeaf fixed (k' - (blocks free).length) hfixed') := by
          simp only [blockLeaf, dite_eq_right h']
        rw [hleaf, hleaf']
        show (leafList free).length + leafRank fixed _ < (leafList free).length + leafRank fixed _
        exact Nat.add_lt_add_left (leafRank_blockLeaf_lt fixed _ _ hfixed hfixed' (by omega)) _

/-- **The actual terminal order refines the leaf order:** a terminal
component on a leaf of smaller rank has a smaller `terminalEquivFin` rank. -/
theorem terminalEquivFin_lt_of_leafRank_lt {data : MoleculeData} {wf : data.WellFormed} :
    (tree : CutTree data wf) → (first second : TerminalComponent tree) →
      leafRank tree (terminalLeaf tree first) < leafRank tree (terminalLeaf tree second) →
      (terminalEquivFin tree first : ℕ) < terminalEquivFin tree second
  | .leaf _ _ => fun _ _ h => absurd h (lt_irrefl 0)
  | .cut selection free fixed => fun first second h => by
      rcases first with first | first <;> rcases second with second | second
      · rw [terminalEquivFin_inl, terminalEquivFin_inl]
        exact terminalEquivFin_lt_of_leafRank_lt free first second h
      · exact free_before_fixed selection free fixed first second
      · exfalso
        change (leafList free).length + leafRank fixed (terminalLeaf fixed first) <
          leafRank free (terminalLeaf free second) at h
        have := leafRank_lt_length free (terminalLeaf free second)
        omega
      · rw [terminalEquivFin_inr, terminalEquivFin_inr]
        change (leafList free).length + leafRank fixed (terminalLeaf fixed first) <
          (leafList free).length + leafRank fixed (terminalLeaf fixed second) at h
        show terminalCount free + _ < terminalCount free + _
        exact Nat.add_lt_add_left
          (terminalEquivFin_lt_of_leafRank_lt fixed first second (by omega)) _

/-- **Terminal components of earlier blocks come first** in the actual
`terminalEquivFin` order used by the terminal charts and the ordered word. -/
theorem terminalEquivFin_lt_of_block_lt {data : MoleculeData} {wf : data.WellFormed}
    (tree : CutTree data wf) {k k' : ℕ} (hk : k < (blocks tree).length)
    (hk' : k' < (blocks tree).length) (hlt : k < k')
    (first second : TerminalComponent tree)
    (hfirst : terminalLeaf tree first = blockLeaf tree k hk)
    (hsecond : terminalLeaf tree second = blockLeaf tree k' hk') :
    (terminalEquivFin tree first : ℕ) < terminalEquivFin tree second :=
  terminalEquivFin_lt_of_leafRank_lt tree first second
    (by rw [hfirst, hsecond]; exact leafRank_blockLeaf_lt tree k k' hk hk' hlt)

/-! ## 4. Inherited original masks -/

/-- The presentation family inherited by a leaf through the actual output
presentation families of every cut on its path. -/
def leafPresentations {data : MoleculeData} {wf : data.WellFormed} :
    (tree : CutTree data wf) → (leaf : LeafIndex tree) →
      data.incidence.Definition73AtomBranchPresentationFamily →
      (leafData tree leaf).incidence.Definition73AtomBranchPresentationFamily
  | .leaf _ _ => fun _ presentations => presentations
  | .cut selection free fixed => fun leaf presentations =>
      match leaf with
      | Sum.inl leaf => leafPresentations free leaf
          (generalCutOutputBranchPresentationFamily _ wf selection true
            (generalCutOriginalBranchPresentationFamily wf.linePathWellFormed wf.parentAcyclic
              selection presentations))
      | Sum.inr leaf => leafPresentations fixed leaf
          (generalCutOutputBranchPresentationFamily _ wf selection false
            (generalCutOriginalBranchPresentationFamily wf.linePathWellFormed wf.parentAcyclic
              selection presentations))

/-- Lift a mask on a leaf molecule to the original coordinates through the
exact leaf atom decoder. -/
def leafMaskLift {data : MoleculeData} {wf : data.WellFormed} (tree : CutTree data wf)
    (leaf : LeafIndex tree) (mask : Finset ((leafData tree leaf).incidence.Atom × Bool)) :
    Finset (data.incidence.Atom × Bool) :=
  mask.image fun coordinate => (leafAtom tree leaf coordinate.1, coordinate.2)

/-- The selection a cut of original atoms `A` induces on a leaf. -/
def leafSelection {data : MoleculeData} {wf : data.WellFormed} (tree : CutTree data wf)
    (leaf : LeafIndex tree) (A : Finset data.incidence.Atom) :
    Finset (leafData tree leaf).incidence.Atom :=
  Finset.univ.filter fun atom => leafAtom tree leaf atom ∈ A

theorem treeConsumedMask_leaf (data : MoleculeData) (wf : data.WellFormed)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily) :
    treeConsumedMask (.leaf data wf) presentations = ∅ := rfl

section Cut

variable {data : MoleculeData} {wf : data.WellFormed} (selection : Finset data.incidence.Atom)
  (free : CutTree (generalCutOutputData data wf selection true)
    (generalCutOutputData_wellFormed data wf selection true))
  (fixed : CutTree (generalCutOutputData data wf selection false)
    (generalCutOutputData_wellFormed data wf selection false))
  (presentations : data.incidence.Definition73AtomBranchPresentationFamily)

theorem treeConsumedMask_cut :
    treeConsumedMask (.cut selection free fixed) presentations =
      actualConsumedMask wf.linePathWellFormed presentations selection ∪
        childMaskLift data wf selection true (treeConsumedMask free
          (generalCutOutputBranchPresentationFamily data wf selection true
            (generalCutOriginalBranchPresentationFamily wf.linePathWellFormed wf.parentAcyclic
              selection presentations))) ∪
        childMaskLift data wf selection false (treeConsumedMask fixed
          (generalCutOutputBranchPresentationFamily data wf selection false
            (generalCutOriginalBranchPresentationFamily wf.linePathWellFormed wf.parentAcyclic
              selection presentations))) := rfl

theorem leafPresentations_inl (leaf : LeafIndex free) :
    leafPresentations (.cut selection free fixed) (Sum.inl leaf) presentations =
      leafPresentations free leaf
        (generalCutOutputBranchPresentationFamily data wf selection true
          (generalCutOriginalBranchPresentationFamily wf.linePathWellFormed wf.parentAcyclic
            selection presentations)) := rfl

theorem leafPresentations_inr (leaf : LeafIndex fixed) :
    leafPresentations (.cut selection free fixed) (Sum.inr leaf) presentations =
      leafPresentations fixed leaf
        (generalCutOutputBranchPresentationFamily data wf selection false
          (generalCutOriginalBranchPresentationFamily wf.linePathWellFormed wf.parentAcyclic
            selection presentations)) := rfl

theorem leafSelection_inl (leaf : LeafIndex free) (A : Finset data.incidence.Atom) :
    leafSelection (.cut selection free fixed) (Sum.inl leaf) A =
      leafSelection free leaf (childSelection data wf selection true A) := by
  show Finset.univ.filter
      (fun atom : (leafData free leaf).incidence.Atom =>
        (generalCutOutputAtomEquiv data wf selection true (leafAtom free leaf atom)).val ∈ A) =
    Finset.univ.filter
      (fun atom : (leafData free leaf).incidence.Atom =>
        leafAtom free leaf atom ∈ childSelection data wf selection true A)
  apply Finset.filter_congr
  intro atom _
  simp only [childSelection, Finset.mem_filter, Finset.mem_univ, true_and,
    outputAtomEmbedding_apply]

theorem leafSelection_inr (leaf : LeafIndex fixed) (A : Finset data.incidence.Atom) :
    leafSelection (.cut selection free fixed) (Sum.inr leaf) A =
      leafSelection fixed leaf (childSelection data wf selection false A) := by
  show Finset.univ.filter
      (fun atom : (leafData fixed leaf).incidence.Atom =>
        (generalCutOutputAtomEquiv data wf selection false (leafAtom fixed leaf atom)).val ∈ A) =
    Finset.univ.filter
      (fun atom : (leafData fixed leaf).incidence.Atom =>
        leafAtom fixed leaf atom ∈ childSelection data wf selection false A)
  apply Finset.filter_congr
  intro atom _
  simp only [childSelection, Finset.mem_filter, Finset.mem_univ, true_and,
    outputAtomEmbedding_apply]

theorem childMaskLift_union (side : Bool)
    (first second : Finset ((generalCutOutputData data wf selection side).incidence.Atom × Bool)) :
    childMaskLift data wf selection side (first ∪ second) =
      childMaskLift data wf selection side first ∪ childMaskLift data wf selection side second :=
  Finset.image_union _ _

theorem childMaskLift_leafMaskLift_inl (leaf : LeafIndex free)
    (mask : Finset ((leafData free leaf).incidence.Atom × Bool)) :
    childMaskLift data wf selection true (leafMaskLift free leaf mask) =
      leafMaskLift (.cut selection free fixed) (Sum.inl leaf) mask := by
  unfold childMaskLift leafMaskLift
  rw [Finset.image_image]
  rfl

theorem childMaskLift_leafMaskLift_inr (leaf : LeafIndex fixed)
    (mask : Finset ((leafData fixed leaf).incidence.Atom × Bool)) :
    childMaskLift data wf selection false (leafMaskLift fixed leaf mask) =
      leafMaskLift (.cut selection free fixed) (Sum.inr leaf) mask := by
  unfold childMaskLift leafMaskLift
  rw [Finset.image_image]
  rfl

end Cut

/-- **Grafting one cut adds exactly the mask consumed by that cut**, lifted
through the exact leaf decoders; every previously consumed original
coordinate is retained and no mask is recomputed on child labels. -/
theorem treeConsumedMask_graftAt {data : MoleculeData} {wf : data.WellFormed} :
    (tree : CutTree data wf) → (k : ℕ) → (hk : k < (blocks tree).length) →
      (A : Finset data.incidence.Atom) →
      (presentations : data.incidence.Definition73AtomBranchPresentationFamily) →
      treeConsumedMask (graftAt tree k A) presentations =
        treeConsumedMask tree presentations ∪
          leafMaskLift tree (blockLeaf tree k hk)
            (actualConsumedMask (leafWellFormed tree (blockLeaf tree k hk)).linePathWellFormed
              (leafPresentations tree (blockLeaf tree k hk) presentations)
              (leafSelection tree (blockLeaf tree k hk) A))
  | .leaf data wf => fun k hk A presentations => by
      have hne : (Finset.univ : Finset data.incidence.Atom) ≠ ∅ := by
        intro h
        have : (blocks (.leaf data wf)).length = 0 := by
          show (optionalAtoms Finset.univ).length = 0
          rw [optionalAtoms_of_eq h]
          rfl
        omega
      have hk0 : k = 0 := by
        have : (blocks (.leaf data wf)).length = 1 := by
          show (optionalAtoms Finset.univ).length = 1
          rw [optionalAtoms_of_ne hne]
          rfl
        omega
      subst hk0
      have hgraft : graftAt (.leaf data wf) 0 A =
          .cut (Finset.univ.filter (· ∈ A)) (.leaf _ _) (.leaf _ _) := by
        simp [graftAt, hne]
      rw [hgraft, treeConsumedMask_cut, treeConsumedMask_leaf, treeConsumedMask_leaf,
        treeConsumedMask_leaf]
      show actualConsumedMask wf.linePathWellFormed presentations (Finset.univ.filter (· ∈ A)) ∪
          (∅ : Finset _).image _ ∪ (∅ : Finset _).image _ =
        ∅ ∪ (actualConsumedMask wf.linePathWellFormed presentations
          (Finset.univ.filter (· ∈ A))).image (fun c => (c.1, c.2))
      rw [Finset.image_empty, Finset.image_empty, Finset.union_empty, Finset.union_empty,
        Finset.empty_union]
      exact Finset.image_id'.symm
  | .cut selection free fixed => fun k hk A presentations => by
      by_cases hfree : k < (blocks free).length
      · have hgraft : graftAt (.cut selection free fixed) k A =
            .cut selection (graftAt free k (childSelection _ _ selection true A)) fixed := by
          simp [graftAt, hfree]
        have hleaf : blockLeaf (.cut selection free fixed) k hk =
            Sum.inl (blockLeaf free k hfree) := by
          simp only [blockLeaf, dite_eq_left hfree]
        rw [hgraft, hleaf, treeConsumedMask_cut, treeConsumedMask_cut,
          treeConsumedMask_graftAt free k hfree, childMaskLift_union,
          leafPresentations_inl, leafSelection_inl, childMaskLift_leafMaskLift_inl,
          ← Finset.union_assoc]
        exact Finset.union_right_comm _ _ _
      · have hfixed : k - (blocks free).length < (blocks fixed).length := by
          rw [blocks_length_cut selection free fixed] at hk
          omega
        have hgraft : graftAt (.cut selection free fixed) k A =
            .cut selection free
              (graftAt fixed (k - (blocks free).length)
                (childSelection _ _ selection false A)) := by
          simp [graftAt, hfree]
        have hleaf : blockLeaf (.cut selection free fixed) k hk =
            Sum.inr (blockLeaf fixed (k - (blocks free).length) hfixed) := by
          simp only [blockLeaf, dite_eq_right hfree]
        rw [hgraft, hleaf, treeConsumedMask_cut, treeConsumedMask_cut,
          treeConsumedMask_graftAt fixed _ hfixed, childMaskLift_union,
          leafPresentations_inr, leafSelection_inr, childMaskLift_leafMaskLift_inr]
        exact (Finset.union_assoc _ _ _).symm

/-- Grafting never forgets a consumed original coordinate. -/
theorem treeConsumedMask_subset_graftAt {data : MoleculeData} {wf : data.WellFormed}
    (tree : CutTree data wf) {k : ℕ} (hk : k < (blocks tree).length)
    (A : Finset data.incidence.Atom)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily) :
    treeConsumedMask tree presentations ⊆ treeConsumedMask (graftAt tree k A) presentations := by
  rw [treeConsumedMask_graftAt tree k hk A presentations]
  exact Finset.subset_union_left

end

end Boltzmann.Molecule.ActualProfileCutTree.P818
