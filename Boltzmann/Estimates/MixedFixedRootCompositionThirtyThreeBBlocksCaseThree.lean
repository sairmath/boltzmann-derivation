module

public import Boltzmann.Estimates.MixedFixedRootCompositionThirtyThreeBBlocksOutput
public import Boltzmann.Molecule.MixedFixedRootCompositionThirtyThreeBSeparation

/-!
# The Case 3 leaves of the extended refined co-spine

Locked arXiv:2408.07818v3, Proposition 9.3(2), its printed Case 3 and the
lower gaps of (9.23) (printed pp. 78–82), Definition 8.11(4) (p. 71), and
Definitions 8.3 and 8.16 (pp. 68–73).

`case3Pairs spine` (`MixedFixedRootCompositionThirtyThreeBSeparation`) lists
the atom pairs `(F, G)` of the Case 3 `{33B}` leaves of a co-spine, read as
atoms of the current molecule through the literal atom decoders of the actual
cuts. This file reads them back on the extended refined co-spines:

* `nodeCase3_peelNodeB`: a node built by `peelNodeB` passes the pairs of the
  later nodes through the free-output decoder of its own cut; only a `{33B}`
  block adds pairs, and each of them is the pair of the block's two atoms
  (the leaf's two atoms are distinct and exhaust the leaf, and the actual
  fixed leaf has exactly the block's atoms).
* `case3Pairs_buildB`: every pair of `buildB … rev …`, read in the target, is
  the atom pair of a `thirtyThreeB` block of `rev`.
* `case3Pairs_runCoSpineB`, `case3Pairs_outputCoSpineB`: every pair is the
  atom pair of a `{33B}` component of the run output, in particular of
  `outputMolecule output.word leaf`.

## Nonclaims

Only the pairs of Case 3 leaves are read; no separation (9.23), measure,
kernel or estimate is stated here, and no statement is made about which
`{33B}` components give Case 3 leaves.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MixedFixedRootComposition.Blocks

open MoleculeData.GeneralCutComponents ActualGeneralFreeFullness ActualProfileCutTree
open ActualProfileCutTree.P818 ActualNativeFreeSpine
open RawIncidence RawIncidence.CutComponent RawIncidence.OperationTree
open RawIncidence.OperationTree.P818
open ThirtyThreeB (CoSpineB TwoSidedLeaf case3Pairs outputAtomPair)
open HardSphere.Proposition97Qualified

attribute [local instance] Classical.propDecidable

noncomputable section

local notation "Out" data:max wf:max selection:max side:max =>
  generalCutOutputData data wf selection side

/-! ## The Case 3 pair of one leaf -/

/-- The pair of a Case 3 leaf consists of two distinct atoms exhausting the
leaf. -/
theorem case3Pair_spec {L : MoleculeData} {lwf : L.WellFormed} (leaf : TwoSidedLeaf L lwf)
    {pair : L.incidence.Atom × L.incidence.Atom} (member : pair ∈ leaf.case3Pair) :
    pair.1 ≠ pair.2 ∧ ∀ atom : L.incidence.Atom, atom = pair.1 ∨ atom = pair.2 := by
  cases leaf with
  | serial g => simp [TwoSidedLeaf.case3Pair] at member
  | nonserial g =>
      have equal : pair = (g.F, g.G) := List.mem_singleton.mp member
      subst equal
      exact ⟨g.different, g.exhaustive⟩

/-! ## The pairs passed on by one extended node -/

variable {T : MoleculeData}

/-- A node passes the Case 3 pairs of the later nodes through the
free-output decoder of its own cut, and adds only pairs of the atoms of the
`{33B}` block it peels. -/
def NodeCase3 (R : FreeRemainder T) (B : BlockB T.incidence) (node : PeelNodeB R.data R.wf) :
    Prop :=
  ∀ (free : CutTree (Out R.data R.wf node.selection true)
      (generalCutOutputData_wellFormed R.data R.wf node.selection true))
    (next : CoSpineB free), ∀ pair ∈ case3Pairs (node.node free next),
      (∃ p ∈ case3Pairs next, pair = outputAtomPair R.data R.wf node.selection true p) ∨
        (B.tag = .thirtyThreeB ∧ B.atoms = {R.atom pair.1, R.atom pair.2})

/-- A node that adds no pair. -/
def PlainNode {R : MoleculeData} {wf : R.WellFormed} (node : PeelNodeB R wf) : Prop :=
  ∀ (free : CutTree (Out R wf node.selection true)
      (generalCutOutputData_wellFormed R wf node.selection true))
    (next : CoSpineB free),
    case3Pairs (node.node free next) = (case3Pairs next).map (outputAtomPair R wf node.selection true)

theorem plainNode_ofKept {R : MoleculeData} {wf : R.WellFormed}
    (selection : Finset R.incidence.Atom) (step : KeptStep R wf selection) :
    PlainNode (PeelNodeB.ofKept selection step) :=
  fun _ _ => rfl

theorem plainNode_twoCNodeB (R : MoleculeData) (wf : R.WellFormed) (s : R.incidence.Atom)
    (kind : R.incidence.atomKind s = .C)
    (shape : (Out R wf (Finset.univ.erase s) false).incidence.PieceIsTwo Finset.univ
      Finset.univ) :
    PlainNode (twoCNodeB R wf s kind shape) :=
  plainNode_ofKept _ _

theorem plainNode_twoONodeB (R : MoleculeData) (wf : R.WellFormed) (full : R.IsFull)
    (s : R.incidence.Atom) (hO : R.incidence.atomKind s = .O)
    (shape : ∀ s' : R.incidence.Atom, s' = s →
      (Out R wf (Finset.univ.erase s') false).incidence.PieceIsTwo Finset.univ
        Finset.univ) :
    PlainNode (twoONodeB R wf full s hO shape) := by
  unfold twoONodeB
  dsimp only
  split_ifs
  · exact plainNode_ofKept _ _
  · exact plainNode_ofKept _ _

theorem plainNode_threeCNodeB (R : MoleculeData) (wf : R.WellFormed) (full : R.IsFull)
    (s : R.incidence.Atom) (kind : R.incidence.atomKind s = .C)
    (shape : (Out R wf (Finset.univ.erase s) false).incidence.PieceIsThree Finset.univ
      Finset.univ) (select : Bool) :
    PlainNode (threeCNodeB R wf full s kind shape select) := by
  unfold threeCNodeB
  split_ifs
  · exact fun _ _ => rfl
  · exact plainNode_ofKept _ _

theorem plainNode_threeONodeB (R : MoleculeData) (wf : R.WellFormed) (full : R.IsFull)
    (s : R.incidence.Atom) (hO : R.incidence.atomKind s = .O)
    (shape : ∀ s' : R.incidence.Atom, s' = s →
      (Out R wf (Finset.univ.erase s') false).incidence.PieceIsThree Finset.univ
        Finset.univ) (select : Bool) :
    PlainNode (threeONodeB R wf full s hO shape select) := by
  unfold threeONodeB
  dsimp only
  split_ifs
  · exact fun _ _ => rfl
  · exact plainNode_ofKept _ _

theorem plainNode_twoNodeB (twf : T.WellFormed) (R : FreeRemainder T) (B : BlockB T.incidence)
    (rest : Finset T.incidence.Atom) (v : TwoValidB B rest) (disjoint : Disjoint B.atoms rest)
    (image : ∀ y, y ∈ B.atoms ∪ rest ↔ y ∈ Set.range R.atom) :
    PlainNode (twoNodeB twf R B rest v disjoint image) := by
  unfold twoNodeB
  dsimp only
  split_ifs
  · exact plainNode_twoCNodeB _ _ _ _ _
  · exact plainNode_twoONodeB _ _ _ _ _ _

theorem plainNode_threeNodeB (R : FreeRemainder T) (B : BlockB T.incidence)
    (rest : Finset T.incidence.Atom) (v : ThreeValidB B rest) (disjoint : Disjoint B.atoms rest)
    (image : ∀ y, y ∈ B.atoms ∪ rest ↔ y ∈ Set.range R.atom) :
    PlainNode (threeNodeB R B rest v disjoint image) := by
  unfold threeNodeB
  dsimp only
  split_ifs
  · exact plainNode_threeCNodeB _ _ _ _ _ _ _
  · exact plainNode_threeONodeB _ _ _ _ _ _ _

/-- The pairs of a `{33B}` node: its own leaf pair is the block's atom pair. -/
theorem nodeCase3_thirtyThreeBNode (twf : T.WellFormed) (treg : T.incidence.IsRegular)
    (noTwo : T.incidence.NoTwoOvSegments) (R : FreeRemainder T) (B : BlockB T.incidence)
    (rest : Finset T.incidence.Atom) (v : ThirtyThreeBValid B rest)
    (disjoint : Disjoint B.atoms rest)
    (image : ∀ y, y ∈ B.atoms ∪ rest ↔ y ∈ Set.range R.atom) (htag : B.tag = .thirtyThreeB) :
    NodeCase3 R B (thirtyThreeBNode twf treg noTwo R B rest v disjoint image) := by
  intro free next pair member
  have split : case3Pairs ((thirtyThreeBNode twf treg noTwo R B rest v disjoint image).node
      free next) =
      (leafOfThirtyThreeB twf treg noTwo R B rest v disjoint image).case3Pair.map
          (outputAtomPair R.data R.wf (Finset.univ.filter (fun a => R.atom a ∉ B.atoms)) false) ++
        (case3Pairs next).map
          (outputAtomPair R.data R.wf (Finset.univ.filter (fun a => R.atom a ∉ B.atoms)) true) :=
    rfl
  rw [split, List.mem_append] at member
  rcases member with own | later
  · right
    refine ⟨htag, ?_⟩
    obtain ⟨p, pMember, rfl⟩ := List.mem_map.mp own
    obtain ⟨different, exhaustive⟩ := case3Pair_spec _ pMember
    have whole : (Finset.univ : Finset (Out R.data R.wf
        (Finset.univ.filter (fun a => R.atom a ∉ B.atoms)) false).incidence.Atom) =
        {p.1, p.2} := by
      ext a
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      exact exhaustive a
    have atoms := fixedLeaf_atoms R B.atoms (fun x hx => (image x).mp (Finset.mem_union_left _ hx))
    rw [whole] at atoms
    refine atoms.symm.trans ?_
    simp only [Finset.map_insert, Finset.map_singleton]
    rfl
  · left
    obtain ⟨p, pMember, rfl⟩ := List.mem_map.mp later
    exact ⟨p, pMember, rfl⟩

/-- **The pairs passed on by every node of `peelNodeB`.** -/
theorem nodeCase3_peelNodeB (twf : T.WellFormed) (treg : T.incidence.IsRegular)
    (noTwo : T.incidence.NoTwoOvSegments) (R : FreeRemainder T) (B : BlockB T.incidence)
    (rest : Finset T.incidence.Atom) (valid : B.Valid (Finset.univ \ rest))
    (disjoint : Disjoint B.atoms rest)
    (image : ∀ y, y ∈ B.atoms ∪ rest ↔ y ∈ Set.range R.atom) :
    NodeCase3 R B (peelNodeB twf treg noTwo R B rest valid disjoint image) := by
  have ofPlain : ∀ node : PeelNodeB R.data R.wf, PlainNode node → NodeCase3 R B node := by
    intro node plain free next pair member
    rw [plain free next] at member
    obtain ⟨p, pMember, rfl⟩ := List.mem_map.mp member
    exact Or.inl ⟨p, pMember, rfl⟩
  have key : ∀ (tag : TagB) (htag : B.tag = tag),
      NodeCase3 R B (peelNodeOfTagB twf treg noTwo R B rest tag htag valid disjoint image) := by
    intro tag htag
    cases tag with
    | two => exact ofPlain _ (plainNode_twoNodeB twf R B rest _ disjoint image)
    | three => exact ofPlain _ (plainNode_threeNodeB R B rest _ disjoint image)
    | isolated => exact ofPlain _ (plainNode_ofKept _ _)
    | thirtyThreeB =>
        exact nodeCase3_thirtyThreeBNode twf treg noTwo R B rest _ disjoint image htag
  exact key B.tag rfl

/-! ## The pairs of the extended co-spine -/

/-- **Case 3 readback of `buildB`.** Every Case 3 pair of the built co-spine,
read in the target, is the atom pair of a `thirtyThreeB` block of the
reversed plan. -/
theorem case3Pairs_buildB (twf : T.WellFormed) (treg : T.incidence.IsRegular)
    (noTwo : T.incidence.NoTwoOvSegments) :
    ∀ (R : FreeRemainder T) (rev : List (BlockB T.incidence)) (valid : RevValidB ∅ rev)
      (image : ∀ x, x ∈ atomsOfB rev ↔ x ∈ Set.range R.atom),
      ∀ pair ∈ case3Pairs (buildB twf treg noTwo R rev valid image).2,
        ∃ B ∈ rev, B.tag = .thirtyThreeB ∧ B.atoms = {R.atom pair.1, R.atom pair.2}
  | R, [], valid, image => by
      intro pair member
      rw [buildB_nil] at member
      simp [case3Pairs] at member
  | R, [B], valid, image => by
      intro pair member
      rw [buildB_singleton] at member
      simp [case3Pairs] at member
  | R, B :: B' :: rest, valid, image => by
      intro pair member
      rw [buildB_cons_cons] at member
      rcases nodeCase3_peelNodeB twf treg noTwo R B _ valid.1 valid.2.1 (image_headB image)
          _ _ pair member with ⟨p, pMember, rfl⟩ | ⟨htag, hatoms⟩
      · obtain ⟨B'', B''Member, B''Tag, B''Atoms⟩ := case3Pairs_buildB twf treg noTwo _
          (B' :: rest) valid.2.2
          (image_nextB twf treg noTwo R B (B' :: rest) valid.1 valid.2.1 image) p pMember
        exact ⟨B'', List.mem_cons_of_mem _ B''Member, B''Tag, B''Atoms⟩
      · exact ⟨B, List.mem_cons_self, htag, hatoms⟩

/-- A `thirtyThreeB` block of the refined plan is a whole `{33B}` component of
the run output. -/
theorem thirtyThreeB_of_mem_refinePlanFromB {M : RawIncidence} (select : ℕ → Bool) :
    ∀ (i : ℕ) (mol : M.CutMolecule) (B : BlockB M), B ∈ refinePlanFromB select i mol →
      B.tag = .thirtyThreeB → ∃ X ∈ mol, X.IsThirtyThreeB ∧ B.atoms = X.atoms
  | _, [], _, h, _ => by simp [refinePlanFromB] at h
  | i, X :: rest, B, h, htag => by
      simp only [refinePlanFromB, List.mem_append] at h
      rcases h with h | h
      · unfold refineComponentB at h
        split_ifs at h with h1 h2 h3 h4 h5
        · simp only [List.mem_singleton] at h; subst h; simp at htag
        · simp only [List.mem_singleton] at h; subst h; simp at htag
        · simp only [List.mem_singleton] at h; subst h; simp at htag
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with h | h <;> subst h <;> simp at htag
        · simp only [List.mem_singleton] at h
          subst h
          exact ⟨X, List.mem_cons_self, h5, rfl⟩
        · simp at h
      · obtain ⟨Y, hY, hB, hatoms⟩ := thirtyThreeB_of_mem_refinePlanFromB select (i + 1) rest B h
          htag
        exact ⟨Y, List.mem_cons_of_mem _ hY, hB, hatoms⟩

section Run

variable {V : Type}

/-- **Case 3 readback of `runCoSpineB`.** Every Case 3 pair of the extended
refined co-spine of a run output is the atom pair of a `{33B}` component of
that run output. -/
theorem case3Pairs_runCoSpineB (twf : T.WellFormed) (full : T.IsFull)
    (noTwo : T.incidence.NoTwoOvSegments) (select : ℕ → Bool)
    {t : OperationTree T.incidence V} (b : Branch t) (restriction : Set V)
    (legal : b.Legal ⟨initialMolecule T, restriction⟩)
    (shapes : ∀ X ∈ (b.run ⟨initialMolecule T, restriction⟩).molecule,
      X.IsElementary ∧ (X.IsThirtyThreeB → ∀ a ∈ X.atoms, T.incidence.atomKind a = .C)) :
    ∀ pair ∈ case3Pairs (runCoSpineB twf full noTwo select b restriction legal shapes).2,
      ∃ X ∈ (b.run ⟨initialMolecule T, restriction⟩).molecule,
        X.IsThirtyThreeB ∧ X.atoms = {pair.1, pair.2} := by
  intro pair member
  obtain ⟨B, BMember, BTag, BAtoms⟩ := case3Pairs_buildB twf
    (T.incidence.isRegular_of_isFull full) noTwo (FreeRemainder.root T twf full) _ _ _ pair
    member
  obtain ⟨X, XMember, XShape, XAtoms⟩ := thirtyThreeB_of_mem_refinePlanFromB select 0 _ B
    (List.mem_reverse.mp BMember) BTag
  exact ⟨X, XMember, XShape, XAtoms.symm.trans BAtoms⟩

end Run

section Output

variable {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}
  {constants : Constants} {input : QualifiedSourceInput source family d epsilon}

/-- **Case 3 readback of `outputCoSpineB`.** Every Case 3 pair of the
extended refined co-spine of a word leaf is the atom pair of a `{33B}`
component of the leaf's output molecule. -/
theorem case3Pairs_outputCoSpineB (output : Output constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments) :
    ∀ pair ∈ case3Pairs (outputCoSpineB output leaf select noTwo).2,
      ∃ X ∈ outputMolecule output.word leaf, X.IsThirtyThreeB ∧ X.atoms = {pair.1, pair.2} :=
  case3Pairs_runCoSpineB _ _ _ select leaf.2 Set.univ (output.legal leaf)
    (output_shapesB output leaf)

end Output

end

end Boltzmann.Molecule.MixedFixedRootComposition.Blocks
