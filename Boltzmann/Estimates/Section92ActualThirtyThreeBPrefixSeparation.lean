module

public import Boltzmann.Estimates.Section92ActualWordBuildPrefixB
public import Boltzmann.Estimates.MixedFixedRootCompositionThirtyThreeBOutput
public import Boltzmann.Estimates.MixedFixedRootCompositionThirtyThreeBCore

/-!
# (9.23) along the actual extended build prefix, at every `{33B}` node

Locked arXiv:2408.07818v3, Proposition 9.3(2) with all its cases and the
lower gaps (9.23) (printed pp. 78–82), Definitions 8.3, 8.11 and 8.12
(pp. 68–72), and Proposition 8.18 with (8.9) (p. 74).

`case3Pairs` (`MixedFixedRootCompositionThirtyThreeBSeparation`) lists only the
two atoms of the Case 3 `{33B}` leaves of a co-spine. The fold along the
actual extended build prefix (`Section92ActualWordBuildPrefixB`) pays EVERY
`{33B}` node through its leaf kernel, so here the separation (9.23) is carried
at the two atoms of every `{33B}` leaf, serial or Case 3, from the target state
of a word leaf to the leaf state of every `{33B}` node of the prefix.

* `TwoSidedLeaf.atomPair`: the two atoms `(F, G)` of every `{33B}` leaf (the
  `TwoEndsData` atoms of a serial geometry, the `F`, `G` of a Case 3
  geometry), distinct (`TwoSidedLeaf.atomPair_ne`) and exhausting the leaf
  (`TwoSidedLeaf.atomPair_exhaustive`); a Case 3 leaf's `case3Pair` is this
  pair (`TwoSidedLeaf.eq_atomPair_of_mem_case3Pair`).
  `TwoSidedLeaf.gaps_of_separatedAt`: `SeparatedAt` at these two atoms is the
  clock gap `ε ^ υ ≤ |t_F - t_G|` and, at every atom of the leaf, the velocity
  gap `ε ^ υ ≤ ‖v_e - v_e'‖` of any two distinct incident edges,
  `υ = RawIncidence.upsilon d`.
* `thirtyThreeBPairs spine`: the pairs of all `{33B}` leaves of a co-spine, as
  atoms of the CURRENT molecule, read through the literal atom decoders of the
  actual cuts exactly as `case3Pairs` (`outputAtomPair`: side `false` for the
  node's own leaf, side `true` for the pairs of the later nodes). It contains
  `case3Pairs` (`mem_thirtyThreeBPairs_of_mem_case3Pairs`).
  `thirtyThreeBPairs_outputCoSpineB`: every such pair of the extended word
  co-spine is the atom pair of a `{33B}` component of the leaf output
  `outputMolecule` (the proof of `case3Pairs_outputCoSpineBCore`, for all `{33B}`
  blocks).
* `actual_build_prefix_separatedB`: at a regular target state separated at
  every pair of `thirtyThreeBPairs (outputCoSpineBCore …).2`, every guarded prefix
  state `actualBuildPrefixStateB … n` is regular and separated, in the
  incidence of `actualBuildPrefixFreeRemainderB … n`, at every pair of
  `thirtyThreeBPairs (actualBuildPrefixSpineB … n).2`. Each step is the literal
  free reader of the peel node's own cut (`actual_build_prefix_headB`); the
  continuation's pairs are side-`true` images of pairs of the head spine, for
  every node kind of `ActualPrefixNodeCasesB` (`later_mem_thirtyThreeBPairs`),
  transported by `separatedAt_outputState`; regular contact by
  `ActualRawTerminalFreeDescent.freeReader_regularContact`.
* `leafReader_separatedAt_of_thirtyThreeB`, `leafReader_separatedAt_of_spine_eq`,
  `actual_build_prefix_parent_leaf_separatedB`: at a `{33B}` node with
  selection `σ` and leaf `ℓ`, every regular parent state separated at the
  pairs of the node's spine reads, through the side-`false` reader
  `leafReader R.data R.wf σ d` of the node's own cut, a leaf state separated
  at `ℓ`'s own two atoms (`separatedAt_outputState`, side `false`);
  `actual_build_prefix_leaf_separatedB` for the actual prefix state.
* `thirtyThreeBPairs_separated_of_components` and
  `actual_build_prefix_separated_of_cellB`: from (9.23) on the leaf cell for
  the `{33B}` components of the word (`ThirtyThreeBSeparatedOnCellCore`), all of
  the above along the actual prefix, at every regular target state at which
  the cell test does not vanish.

## Nonclaims

The separation of the target state (or `ThirtyThreeBSeparatedOnCellCore`) is a
hypothesis; it is not derived here. Its intended producer is GAIN's export
"no weak degeneracy on the lower carrier" for the `{33B}` components of the
word (printed p. 169) through HUB's
`Section92ThirtyThreeBAnalysisDispatch.lower_thirtyThreeB_all_incident_gaps`.
Nothing is claimed off the regular states; the prefix guard is the one of
`actualPrefixB`. No measure, kernel, mass bound or estimate is stated, and no
existing statement is changed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section92ActualThirtyThreeBPrefixSeparation

open Boltzmann.Molecule
open HardSphere.Proposition97Qualified
open RawIncidence RawIncidence.CutComponent RawIncidence.OperationTree
open RawIncidence.OperationTree.P818
open MixedFixedRootComposition MixedFixedRootComposition.Blocks
open MixedFixedRootComposition.ThirtyThreeB (CoSpineB CoSpineBOn TwoSidedLeaf SeparatedAt
  outputAtomPair case3Pairs leafReader separatedAt_outputState wordCellTest)
open MoleculeData.GeneralCutComponents ActualGeneralFreeFullness ActualProfileCutTree
open ActualProfileCutTree.P818 ActualNativeFreeSpine
open Section92ActualWordBuildPrefixB
open scoped ENNReal

attribute [local instance] Classical.propDecidable

noncomputable section

local notation "Out" data:max wf:max selection:max side:max =>
  generalCutOutputData data wf selection side

/-! ## The two atoms of every `{33B}` leaf -/

/-- **The two atoms `(F, G)` of a `{33B}` leaf**, serial or Case 3: the higher
atom, carrying the fixed top end, and the lower atom, carrying the fixed
bottom end. -/
def TwoSidedLeaf.atomPair {L : MoleculeData} {lwf : L.WellFormed} :
    TwoSidedLeaf L lwf → L.incidence.Atom × L.incidence.Atom
  | .serial g => (g.twoEnds.F, g.twoEnds.G)
  | .nonserial g => (g.F, g.G)

section Leaf

variable {L : MoleculeData} {lwf : L.WellFormed}

/-- The two atoms of a `{33B}` leaf are distinct. -/
theorem TwoSidedLeaf.atomPair_ne (piece : TwoSidedLeaf L lwf) :
    (TwoSidedLeaf.atomPair piece).1 ≠ (TwoSidedLeaf.atomPair piece).2 := by
  cases piece with
  | serial g => exact g.twoEnds.different
  | nonserial g => exact g.different

/-- The two atoms of a `{33B}` leaf exhaust the leaf. -/
theorem TwoSidedLeaf.atomPair_exhaustive (piece : TwoSidedLeaf L lwf) (atom : L.incidence.Atom) :
    atom = (TwoSidedLeaf.atomPair piece).1 ∨ atom = (TwoSidedLeaf.atomPair piece).2 := by
  cases piece with
  | serial g => exact g.twoEnds.exhaustive atom
  | nonserial g => exact g.exhaustive atom

/-- The pair of a Case 3 leaf is its atom pair. -/
theorem TwoSidedLeaf.eq_atomPair_of_mem_case3Pair (piece : TwoSidedLeaf L lwf)
    {pair : L.incidence.Atom × L.incidence.Atom} (member : pair ∈ piece.case3Pair) :
    pair = TwoSidedLeaf.atomPair piece := by
  cases piece with
  | serial g => simp [ThirtyThreeB.TwoSidedLeaf.case3Pair] at member
  | nonserial g => exact List.mem_singleton.mp member

/-- **The (9.23) gaps of a `{33B}` leaf state**: `SeparatedAt` at the leaf's two
atoms is the clock gap of the two atoms and, since they exhaust the leaf, the
velocity gap of any two distinct edges at EVERY atom of the leaf. -/
theorem TwoSidedLeaf.gaps_of_separatedAt (piece : TwoSidedLeaf L lwf) {d : ℕ} {epsilon : ℝ}
    {state : Definition73AllEdgeRealAssociatedVariables d L.incidence}
    (separated : SeparatedAt L.incidence d epsilon (TwoSidedLeaf.atomPair piece).1
      (TwoSidedLeaf.atomPair piece).2 state) :
    epsilon ^ RawIncidence.upsilon d ≤
        |state.2 (TwoSidedLeaf.atomPair piece).1 - state.2 (TwoSidedLeaf.atomPair piece).2| ∧
      ∀ (atom : L.incidence.Atom) (edge edge' : L.incidence.Edge), edge ≠ edge' →
        (∃ side, L.incidence.EdgeAtAtomOnSide atom side edge) →
        (∃ side, L.incidence.EdgeAtAtomOnSide atom side edge') →
        epsilon ^ RawIncidence.upsilon d ≤ ‖(state.1 edge).2 - (state.1 edge').2‖ :=
  ⟨separated.1, fun atom edge edge' different incident incident' =>
    separated.2 atom (TwoSidedLeaf.atomPair_exhaustive piece atom) edge edge' different
      incident incident'⟩

end Leaf

/-! ## The `{33B}` atom pairs of a co-spine -/

/-- **The `{33B}` atom pairs of a co-spine**, as atoms of the current
molecule: the node's own `{33B}` leaf through the fixed-output decoder, the
pairs of the later nodes through the free-output decoder (as `case3Pairs`, for
every `{33B}` leaf). -/
def thirtyThreeBPairs {data : MoleculeData} {wf : data.WellFormed} {tree : CutTree data wf}
    (spine : CoSpineB tree) : List (data.incidence.Atom × data.incidence.Atom) :=
  match spine with
  | .leaf _ _ => []
  | .kept selection _ _ next => (thirtyThreeBPairs next).map (outputAtomPair _ wf selection true)
  | .thirtyThreeB selection piece _ next =>
      outputAtomPair _ wf selection false (TwoSidedLeaf.atomPair piece) ::
        (thirtyThreeBPairs next).map (outputAtomPair _ wf selection true)
  | .normalSelect deletion _ _ next =>
      (thirtyThreeBPairs next).map (outputAtomPair _ deletion.sourceWellFormed _ true)
  | .collisionSelect path _ _ _ _ next =>
      (thirtyThreeBPairs next).map (outputAtomPair _ path _ true)

/-- Every Case 3 pair of a co-spine is one of its `{33B}` pairs. -/
theorem mem_thirtyThreeBPairs_of_mem_case3Pairs {data : MoleculeData} {wf : data.WellFormed}
    {tree : CutTree data wf} (spine : CoSpineB tree) :
    ∀ pair ∈ case3Pairs spine, pair ∈ thirtyThreeBPairs spine := by
  induction spine with
  | leaf _ _ =>
      intro pair member
      simp [ThirtyThreeB.case3Pairs] at member
  | kept selection step free next ih =>
      intro pair member
      obtain ⟨p, pMember, rfl⟩ := List.mem_map.mp member
      exact List.mem_map.mpr ⟨p, ih p pMember, rfl⟩
  | thirtyThreeB selection piece free next ih =>
      intro pair member
      rcases List.mem_append.mp member with own | later
      · obtain ⟨p, pMember, rfl⟩ := List.mem_map.mp own
        rw [TwoSidedLeaf.eq_atomPair_of_mem_case3Pair piece pMember]
        exact List.mem_cons_self
      · obtain ⟨p, pMember, rfl⟩ := List.mem_map.mp later
        exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨p, ih p pMember, rfl⟩)
  | normalSelect deletion shape free next ih =>
      intro pair member
      obtain ⟨p, pMember, rfl⟩ := List.mem_map.mp member
      exact List.mem_map.mpr ⟨p, ih p pMember, rfl⟩
  | collisionSelect path site kind shape free next ih =>
      intro pair member
      obtain ⟨p, pMember, rfl⟩ := List.mem_map.mp member
      exact List.mem_map.mpr ⟨p, ih p pMember, rfl⟩

/-! ## Readback to the `{33B}` components of the leaf output -/

section Readback

variable {T : MoleculeData}

/-- A node passes the `{33B}` pairs of the later nodes through the free-output
decoder of its own cut, and adds only pairs of the atoms of the `{33B}` block
it peels. -/
private def NodePairs (R : FreeRemainder T) (B : BlockB T.incidence)
    (node : PeelNodeB R.data R.wf) : Prop :=
  ∀ (free : CutTree (Out R.data R.wf node.selection true)
      (generalCutOutputData_wellFormed R.data R.wf node.selection true))
    (next : CoSpineB free), ∀ pair ∈ thirtyThreeBPairs (node.node free next),
      (∃ p ∈ thirtyThreeBPairs next, pair = outputAtomPair R.data R.wf node.selection true p) ∨
        (B.tag = .thirtyThreeB ∧ B.atoms = {R.atom pair.1, R.atom pair.2})

/-- A node that adds no pair. -/
private def PlainPairs {R : MoleculeData} {wf : R.WellFormed} (node : PeelNodeB R wf) : Prop :=
  ∀ (free : CutTree (Out R wf node.selection true)
      (generalCutOutputData_wellFormed R wf node.selection true))
    (next : CoSpineB free),
    thirtyThreeBPairs (node.node free next) =
      (thirtyThreeBPairs next).map (outputAtomPair R wf node.selection true)

private theorem plainPairs_ofKept {R : MoleculeData} {wf : R.WellFormed}
    (selection : Finset R.incidence.Atom) (step : KeptStep R wf selection) :
    PlainPairs (PeelNodeB.ofKept selection step) :=
  fun _ _ => rfl

private theorem plainPairs_twoCNodeB (R : MoleculeData) (wf : R.WellFormed)
    (s : R.incidence.Atom) (kind : R.incidence.atomKind s = .C)
    (shape : (Out R wf (Finset.univ.erase s) false).incidence.PieceIsTwo Finset.univ
      Finset.univ) :
    PlainPairs (twoCNodeB R wf s kind shape) :=
  plainPairs_ofKept _ _

private theorem plainPairs_twoONodeB (R : MoleculeData) (wf : R.WellFormed) (full : R.IsFull)
    (s : R.incidence.Atom) (hO : R.incidence.atomKind s = .O)
    (shape : ∀ s' : R.incidence.Atom, s' = s →
      (Out R wf (Finset.univ.erase s') false).incidence.PieceIsTwo Finset.univ
        Finset.univ) :
    PlainPairs (twoONodeB R wf full s hO shape) := by
  unfold twoONodeB
  dsimp only
  split_ifs
  · exact plainPairs_ofKept _ _
  · exact plainPairs_ofKept _ _

private theorem plainPairs_threeCNodeB (R : MoleculeData) (wf : R.WellFormed) (full : R.IsFull)
    (s : R.incidence.Atom) (kind : R.incidence.atomKind s = .C)
    (shape : (Out R wf (Finset.univ.erase s) false).incidence.PieceIsThree Finset.univ
      Finset.univ) (select : Bool) :
    PlainPairs (threeCNodeB R wf full s kind shape select) := by
  unfold threeCNodeB
  split_ifs
  · exact fun _ _ => rfl
  · exact plainPairs_ofKept _ _

private theorem plainPairs_threeONodeB (R : MoleculeData) (wf : R.WellFormed) (full : R.IsFull)
    (s : R.incidence.Atom) (hO : R.incidence.atomKind s = .O)
    (shape : ∀ s' : R.incidence.Atom, s' = s →
      (Out R wf (Finset.univ.erase s') false).incidence.PieceIsThree Finset.univ
        Finset.univ) (select : Bool) :
    PlainPairs (threeONodeB R wf full s hO shape select) := by
  unfold threeONodeB
  dsimp only
  split_ifs
  · exact fun _ _ => rfl
  · exact plainPairs_ofKept _ _

private theorem plainPairs_twoNodeB (twf : T.WellFormed) (R : FreeRemainder T)
    (B : BlockB T.incidence) (rest : Finset T.incidence.Atom) (v : TwoValidB B rest)
    (disjoint : Disjoint B.atoms rest)
    (image : ∀ y, y ∈ B.atoms ∪ rest ↔ y ∈ Set.range R.atom) :
    PlainPairs (twoNodeB twf R B rest v disjoint image) := by
  unfold twoNodeB
  dsimp only
  split_ifs
  · exact plainPairs_twoCNodeB _ _ _ _ _
  · exact plainPairs_twoONodeB _ _ _ _ _ _

private theorem plainPairs_threeNodeB (R : FreeRemainder T) (B : BlockB T.incidence)
    (rest : Finset T.incidence.Atom) (v : ThreeValidB B rest) (disjoint : Disjoint B.atoms rest)
    (image : ∀ y, y ∈ B.atoms ∪ rest ↔ y ∈ Set.range R.atom) :
    PlainPairs (threeNodeB R B rest v disjoint image) := by
  unfold threeNodeB
  dsimp only
  split_ifs
  · exact plainPairs_threeCNodeB _ _ _ _ _ _ _
  · exact plainPairs_threeONodeB _ _ _ _ _ _ _

/-- The pairs of a `{33B}` node: its own leaf pair is the block's atom pair
(the leaf's two atoms exhaust the leaf, and the actual fixed leaf has exactly
the block's atoms). -/
private theorem nodePairs_thirtyThreeBNode (twf : T.WellFormed) (treg : T.incidence.IsRegular)
    (noTwo : T.incidence.NoTwoOvSegments) (R : FreeRemainder T) (B : BlockB T.incidence)
    (rest : Finset T.incidence.Atom) (v : ThirtyThreeBValid B rest)
    (disjoint : Disjoint B.atoms rest)
    (image : ∀ y, y ∈ B.atoms ∪ rest ↔ y ∈ Set.range R.atom) (htag : B.tag = .thirtyThreeB) :
    NodePairs R B (thirtyThreeBNode twf treg noTwo R B rest v disjoint image) := by
  intro free next pair member
  have split : thirtyThreeBPairs ((thirtyThreeBNode twf treg noTwo R B rest v disjoint image).node
      free next) =
      outputAtomPair R.data R.wf (Finset.univ.filter (fun a => R.atom a ∉ B.atoms)) false
          (TwoSidedLeaf.atomPair (leafOfThirtyThreeB twf treg noTwo R B rest v disjoint image)) ::
        (thirtyThreeBPairs next).map
          (outputAtomPair R.data R.wf (Finset.univ.filter (fun a => R.atom a ∉ B.atoms)) true) :=
    rfl
  rw [split, List.mem_cons] at member
  rcases member with own | later
  · right
    refine ⟨htag, ?_⟩
    subst own
    have whole : (Finset.univ : Finset (Out R.data R.wf
        (Finset.univ.filter (fun a => R.atom a ∉ B.atoms)) false).incidence.Atom) =
        {(TwoSidedLeaf.atomPair (leafOfThirtyThreeB twf treg noTwo R B rest v disjoint image)).1,
          (TwoSidedLeaf.atomPair
            (leafOfThirtyThreeB twf treg noTwo R B rest v disjoint image)).2} := by
      ext a
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      exact TwoSidedLeaf.atomPair_exhaustive _ a
    have atoms := fixedLeaf_atoms R B.atoms (fun x hx => (image x).mp (Finset.mem_union_left _ hx))
    rw [whole] at atoms
    refine atoms.symm.trans ?_
    simp only [Finset.map_insert, Finset.map_singleton]
    rfl
  · left
    obtain ⟨p, pMember, rfl⟩ := List.mem_map.mp later
    exact ⟨p, pMember, rfl⟩

/-- **The pairs passed on by every node of `peelNodeB`.** -/
private theorem nodePairs_peelNodeB (twf : T.WellFormed) (treg : T.incidence.IsRegular)
    (noTwo : T.incidence.NoTwoOvSegments) (R : FreeRemainder T) (B : BlockB T.incidence)
    (rest : Finset T.incidence.Atom) (valid : B.Valid (Finset.univ \ rest))
    (disjoint : Disjoint B.atoms rest)
    (image : ∀ y, y ∈ B.atoms ∪ rest ↔ y ∈ Set.range R.atom) :
    NodePairs R B (peelNodeB twf treg noTwo R B rest valid disjoint image) := by
  have ofPlain : ∀ node : PeelNodeB R.data R.wf, PlainPairs node → NodePairs R B node := by
    intro node plain free next pair member
    rw [plain free next] at member
    obtain ⟨p, pMember, rfl⟩ := List.mem_map.mp member
    exact Or.inl ⟨p, pMember, rfl⟩
  have key : ∀ (tag : TagB) (htag : B.tag = tag),
      NodePairs R B (peelNodeOfTagB twf treg noTwo R B rest tag htag valid disjoint image) := by
    intro tag htag
    cases tag with
    | two => exact ofPlain _ (plainPairs_twoNodeB twf R B rest _ disjoint image)
    | three => exact ofPlain _ (plainPairs_threeNodeB R B rest _ disjoint image)
    | isolated => exact ofPlain _ (plainPairs_ofKept _ _)
    | thirtyThreeB =>
        exact nodePairs_thirtyThreeBNode twf treg noTwo R B rest _ disjoint image htag
  exact key B.tag rfl

/-- **`{33B}` readback of `buildB`.** Every `{33B}` pair of the built
co-spine, read in the target, is the atom pair of a `thirtyThreeB` block of
the reversed plan. -/
theorem thirtyThreeBPairs_buildB (twf : T.WellFormed) (treg : T.incidence.IsRegular)
    (noTwo : T.incidence.NoTwoOvSegments) :
    ∀ (R : FreeRemainder T) (rev : List (BlockB T.incidence)) (valid : RevValidB ∅ rev)
      (image : ∀ x, x ∈ atomsOfB rev ↔ x ∈ Set.range R.atom),
      ∀ pair ∈ thirtyThreeBPairs (buildB twf treg noTwo R rev valid image).2,
        ∃ B ∈ rev, B.tag = .thirtyThreeB ∧ B.atoms = {R.atom pair.1, R.atom pair.2}
  | R, [], valid, image => by
      intro pair member
      rw [buildB_nil] at member
      simp [thirtyThreeBPairs] at member
  | R, [B], valid, image => by
      intro pair member
      rw [buildB_singleton] at member
      simp [thirtyThreeBPairs] at member
  | R, B :: B' :: rest, valid, image => by
      intro pair member
      rw [buildB_cons_cons] at member
      rcases nodePairs_peelNodeB twf treg noTwo R B _ valid.1 valid.2.1 (image_headB image)
          _ _ pair member with ⟨p, pMember, rfl⟩ | ⟨htag, hatoms⟩
      · obtain ⟨B'', B''Member, B''Tag, B''Atoms⟩ := thirtyThreeBPairs_buildB twf treg noTwo _
          (B' :: rest) valid.2.2
          (image_nextB twf treg noTwo R B (B' :: rest) valid.1 valid.2.1 image) p pMember
        exact ⟨B'', List.mem_cons_of_mem _ B''Member, B''Tag, B''Atoms⟩
      · exact ⟨B, List.mem_cons_self, htag, hatoms⟩

section Run

variable {V : Type}

/-- **`{33B}` readback of `runCoSpineB`.** Every `{33B}` pair of the extended
refined co-spine of a run output is the atom pair of a `{33B}` component of
that run output. -/
theorem thirtyThreeBPairs_runCoSpineB (twf : T.WellFormed) (full : T.IsFull)
    (noTwo : T.incidence.NoTwoOvSegments) (select : ℕ → Bool)
    {t : OperationTree T.incidence V} (b : Branch t) (restriction : Set V)
    (legal : b.Legal ⟨initialMolecule T, restriction⟩)
    (shapes : ∀ X ∈ (b.run ⟨initialMolecule T, restriction⟩).molecule,
      X.IsElementary ∧ (X.IsThirtyThreeB → ∀ a ∈ X.atoms, T.incidence.atomKind a = .C)) :
    ∀ pair ∈ thirtyThreeBPairs (runCoSpineB twf full noTwo select b restriction legal shapes).2,
      ∃ X ∈ (b.run ⟨initialMolecule T, restriction⟩).molecule,
        X.IsThirtyThreeB ∧ X.atoms = {pair.1, pair.2} := by
  intro pair member
  obtain ⟨B, BMember, BTag, BAtoms⟩ := thirtyThreeBPairs_buildB twf
    (T.incidence.isRegular_of_isFull full) noTwo (FreeRemainder.root T twf full) _ _ _ pair
    member
  obtain ⟨X, XMember, XShape, XAtoms⟩ := thirtyThreeB_of_mem_refinePlanFromB select 0 _ B
    (List.mem_reverse.mp BMember) BTag
  exact ⟨X, XMember, XShape, XAtoms.symm.trans BAtoms⟩

end Run

end Readback

/-! ## One step of the actual prefix -/

/-- **Every actual prefix node passes the `{33B}` pairs of its continuation**
through the free-output decoder of its own cut: kept, `{33B}`, selected O and
selected C nodes alike. -/
theorem later_mem_thirtyThreeBPairs {data : MoleculeData} {wf : data.WellFormed}
    {node : PeelNodeB data wf} (nodeCases : ActualPrefixNodeCasesB data wf node)
    (free : CutTree (Out data wf node.selection true)
      (generalCutOutputData_wellFormed data wf node.selection true))
    (next : CoSpineB free) :
    ∀ pair ∈ thirtyThreeBPairs next,
      outputAtomPair data wf node.selection true pair ∈ thirtyThreeBPairs (node.node free next) := by
  intro pair member
  rcases nodeCases with ⟨selection, step, rfl⟩ | ⟨selection, piece, rfl⟩ |
    ⟨target, deletion, shape, rfl⟩ | ⟨site, kind, shape, rfl⟩
  · exact List.mem_map.mpr ⟨pair, member, rfl⟩
  · exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨pair, member, rfl⟩)
  · exact List.mem_map.mpr ⟨pair, member, rfl⟩
  · exact List.mem_map.mpr ⟨pair, member, rfl⟩

/-- **The leaf of a `{33B}` node is separated**: a regular parent state
separated at the `{33B}` pairs of the node's spine reads, through the
fixed-output reader of the node's own cut, a leaf state separated at the
leaf's own two atoms. -/
theorem leafReader_separatedAt_of_thirtyThreeB {data : MoleculeData} {wf : data.WellFormed}
    {selection : Finset data.incidence.Atom}
    (piece : TwoSidedLeaf (Out data wf selection false)
      (generalCutOutputData_wellFormed data wf selection false))
    (free : CutTree (Out data wf selection true)
      (generalCutOutputData_wellFormed data wf selection true))
    (next : CoSpineB free) {d : ℕ} {epsilon : ℝ}
    (parent : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (regular : ∀ atom, parent ∈
      (canonicalFamily wf atom).definition73RegularContactStateSet epsilon)
    (separated : ∀ pair ∈ thirtyThreeBPairs (CoSpineB.thirtyThreeB selection piece free next),
      SeparatedAt data.incidence d epsilon pair.1 pair.2 parent) :
    SeparatedAt (Out data wf selection false).incidence d epsilon
      (TwoSidedLeaf.atomPair piece).1 (TwoSidedLeaf.atomPair piece).2
      (leafReader data wf selection d parent) :=
  separatedAt_outputState data wf selection (canonicalFamily wf) false parent regular _ _
    (separated (outputAtomPair data wf selection false (TwoSidedLeaf.atomPair piece))
      List.mem_cons_self)

/-- The same, for a spine given by an equation (the form exposed by
`actual_build_prefix_headB` at a `{33B}` node). -/
theorem leafReader_separatedAt_of_spine_eq {data : MoleculeData} {wf : data.WellFormed}
    {spine : CoSpineBOn data wf} {selection : Finset data.incidence.Atom}
    {piece : TwoSidedLeaf (Out data wf selection false)
      (generalCutOutputData_wellFormed data wf selection false)}
    {free : CutTree (Out data wf selection true)
      (generalCutOutputData_wellFormed data wf selection true)}
    {next : CoSpineB free}
    (spineEq : spine = ⟨.cut selection free (.leaf _ _), .thirtyThreeB selection piece free next⟩)
    {d : ℕ} {epsilon : ℝ} (parent : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (regular : ∀ atom, parent ∈
      (canonicalFamily wf atom).definition73RegularContactStateSet epsilon)
    (separated : ∀ pair ∈ thirtyThreeBPairs spine.2,
      SeparatedAt data.incidence d epsilon pair.1 pair.2 parent) :
    SeparatedAt (Out data wf selection false).incidence d epsilon
      (TwoSidedLeaf.atomPair piece).1 (TwoSidedLeaf.atomPair piece).2
      (leafReader data wf selection d parent) := by
  subst spineEq
  exact leafReader_separatedAt_of_thirtyThreeB piece free next parent regular separated

/-- The prefix facts move along the remainder cast of the head lemma. -/
private theorem transport_prefix_spine_facts {target : MoleculeData} {d : ℕ}
    (property : (R : FreeRemainder target) → CoSpineBOn R.data R.wf →
      Definition73AllEdgeRealAssociatedVariables d R.data.incidence → Prop)
    {first second : FreeRemainder target} (sameRemainder : first = second)
    (spine : CoSpineBOn first.data first.wf)
    {firstState : Definition73AllEdgeRealAssociatedVariables d first.data.incidence}
    {secondState : Definition73AllEdgeRealAssociatedVariables d second.data.incidence}
    (sameState : HEq firstState secondState)
    (facts : property second
      (Eq.mp (congrArg (fun R : FreeRemainder target => CoSpineBOn R.data R.wf) sameRemainder)
        spine) secondState) :
    property first spine firstState := by
  cases sameRemainder
  cases sameState
  exact facts

/-! ## The actual extended prefix -/

section Output

variable {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}
  {constants : Constants} {input : QualifiedSourceInput source family d epsilon}

/-- **`{33B}` readback of `outputCoSpineBCore`.** Every `{33B}` pair of the
extended refined co-spine of a word leaf is the atom pair of a `{33B}`
component of the leaf's output molecule. -/
theorem thirtyThreeBPairs_outputCoSpineB (output : PerLeafCore constants input)
    (leaf : Leaf output.word) (select : ℕ → Bool)
    (noTwo : source.molecule.data.incidence.NoTwoOvSegments) :
    ∀ pair ∈ thirtyThreeBPairs (outputCoSpineBCore output leaf select noTwo).2,
      ∃ X ∈ outputMolecule output.word leaf, X.IsThirtyThreeB ∧ X.atoms = {pair.1, pair.2} :=
  thirtyThreeBPairs_runCoSpineB _ _ _ select leaf.2 Set.univ (output.legal leaf)
    (output_shapesBCore output leaf)

/-- **(9.23) at the `{33B}` components of a leaf output** gives (9.23) at every
`{33B}` pair of the extended word co-spine. -/
theorem thirtyThreeBPairs_separated_of_components (output : PerLeafCore constants input)
    (leaf : Leaf output.word) (select : ℕ → Bool)
    (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (state : Definition73AllEdgeRealAssociatedVariables d (output.word.target leaf.1).incidence)
    (separated : ∀ X ∈ outputMolecule output.word leaf, X.IsThirtyThreeB →
      ∀ x y, X.atoms = {x, y} →
        SeparatedAt (output.word.target leaf.1).incidence d epsilon x y state) :
    ∀ pair ∈ thirtyThreeBPairs (outputCoSpineBCore output leaf select noTwo).2,
      SeparatedAt (output.word.target leaf.1).incidence d epsilon pair.1 pair.2 state := by
  intro pair member
  obtain ⟨X, hX, hB, atoms⟩ :=
    thirtyThreeBPairs_outputCoSpineB output leaf select noTwo pair member
  exact separated X hX hB pair.1 pair.2 atoms

/-- **(9.23) along the actual extended build prefix.** At a regular target
state separated at every `{33B}` pair of the extended word co-spine, every
guarded prefix state is regular and separated at every `{33B}` pair of its
prefix spine, in the incidence of its prefix remainder. -/
theorem actual_build_prefix_separatedB (output : PerLeafCore constants input)
    (leaf : Leaf output.word) (select : ℕ → Bool)
    (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (state : Definition73AllEdgeRealAssociatedVariables d (output.word.target leaf.1).incidence)
    (regular : ∀ atom, state ∈ (canonicalFamily (output.word.trace leaf.1).target_wellFormed
      atom).definition73RegularContactStateSet epsilon)
    (separated : ∀ pair ∈ thirtyThreeBPairs (outputCoSpineBCore output leaf select noTwo).2,
      SeparatedAt (output.word.target leaf.1).incidence d epsilon pair.1 pair.2 state)
    (n : ℕ) (guard : n < (refinePlanB select (outputMolecule output.word leaf)).length ∨ n = 0) :
    let R := actualBuildPrefixFreeRemainderB output leaf select noTwo n
    let read := actualBuildPrefixStateB output leaf select noTwo n d state
    (∀ atom, read ∈ (canonicalFamily R.wf atom).definition73RegularContactStateSet epsilon) ∧
      ∀ pair ∈ thirtyThreeBPairs (actualBuildPrefixSpineB output leaf select noTwo n).2,
        SeparatedAt R.data.incidence d epsilon pair.1 pair.2 read := by
  let target := output.word.target leaf.1
  let property : (R : FreeRemainder target) → CoSpineBOn R.data R.wf →
      Definition73AllEdgeRealAssociatedVariables d R.data.incidence → Prop :=
    fun R spine read =>
      (∀ atom, read ∈ (canonicalFamily R.wf atom).definition73RegularContactStateSet epsilon) ∧
        ∀ pair ∈ thirtyThreeBPairs spine.2,
          SeparatedAt R.data.incidence d epsilon pair.1 pair.2 read
  have prefixes : ∀ index,
      index < (refinePlanB select (outputMolecule output.word leaf)).length ∨ index = 0 →
      property (actualBuildPrefixFreeRemainderB output leaf select noTwo index)
        (actualBuildPrefixSpineB output leaf select noTwo index)
        (actualBuildPrefixStateB output leaf select noTwo index d state) := by
    intro index
    induction index with
    | zero =>
        intro _
        exact ⟨regular, separated⟩
    | succ index previous =>
        intro valid
        have more : index + 1 <
            (refinePlanB select (outputMolecule output.word leaf)).length := by
          rcases valid with before | zero
          · exact before
          · omega
        have inherited := previous (Or.inl (Nat.lt_of_succ_lt more))
        obtain ⟨node, sameR, nodeCases, spineEq, readEq⟩ :=
          actual_build_prefix_headB output leaf select noTwo index more
        let R := actualBuildPrefixFreeRemainderB output leaf select noTwo index
        let read := actualBuildPrefixStateB output leaf select noTwo index d state
        let next : CoSpineBOn (R.peel node.selection).data (R.peel node.selection).wf :=
          Eq.mp (congrArg (fun R : FreeRemainder target => CoSpineBOn R.data R.wf) sameR)
            (actualBuildPrefixSpineB output leaf select noTwo (index + 1))
        have peeled : property (R.peel node.selection) next
            (ActualNativeKeptFreeReadback.freeReader R.data R.wf node.selection d read) := by
          refine ⟨ActualRawTerminalFreeDescent.freeReader_regularContact R.data R.wf
            node.selection d epsilon read (canonicalFamily R.wf)
            (canonicalFamily (R.peel node.selection).wf) inherited.1, ?_⟩
          intro pair member
          have parent : outputAtomPair R.data R.wf node.selection true pair ∈
              thirtyThreeBPairs (actualBuildPrefixSpineB output leaf select noTwo index).2 := by
            rw [spineEq]
            exact later_mem_thirtyThreeBPairs nodeCases next.1 next.2 pair member
          exact separatedAt_outputState R.data R.wf node.selection (canonicalFamily R.wf) true
            read inherited.1 pair.1 pair.2 (inherited.2 _ parent)
        exact transport_prefix_spine_facts property sameR
          (actualBuildPrefixSpineB output leaf select noTwo (index + 1)) (readEq d state) peeled
  exact prefixes n guard

/-- **The leaf of a `{33B}` prefix node, for every parent state**: if the
spine of the prefix at `n` is a `{33B}` node with selection `σ` and leaf `ℓ`,
every regular parent state of the prefix remainder that is separated at the
`{33B}` pairs of the prefix spine reads, through `leafReader … σ d`, a leaf
state separated at `ℓ`'s own two atoms. -/
theorem actual_build_prefix_parent_leaf_separatedB (output : PerLeafCore constants input)
    (leaf : Leaf output.word) (select : ℕ → Bool)
    (noTwo : source.molecule.data.incidence.NoTwoOvSegments) (n : ℕ) :
    let R := actualBuildPrefixFreeRemainderB output leaf select noTwo n
    ∀ (selection : Finset R.data.incidence.Atom)
      (piece : TwoSidedLeaf (Out R.data R.wf selection false)
        (generalCutOutputData_wellFormed R.data R.wf selection false))
      (free : CutTree (Out R.data R.wf selection true)
        (generalCutOutputData_wellFormed R.data R.wf selection true))
      (next : CoSpineB free),
      actualBuildPrefixSpineB output leaf select noTwo n =
          ⟨.cut selection free (.leaf _ _), .thirtyThreeB selection piece free next⟩ →
      ∀ parent : Definition73AllEdgeRealAssociatedVariables d R.data.incidence,
        (∀ atom, parent ∈
          (canonicalFamily R.wf atom).definition73RegularContactStateSet epsilon) →
        (∀ pair ∈ thirtyThreeBPairs (actualBuildPrefixSpineB output leaf select noTwo n).2,
          SeparatedAt R.data.incidence d epsilon pair.1 pair.2 parent) →
        SeparatedAt (Out R.data R.wf selection false).incidence d epsilon
          (TwoSidedLeaf.atomPair piece).1 (TwoSidedLeaf.atomPair piece).2
          (leafReader R.data R.wf selection d parent) := by
  intro R selection piece free next spineEq parent regular separated
  exact leafReader_separatedAt_of_spine_eq spineEq parent regular separated

/-- **The leaf of a `{33B}` prefix node, at the actual prefix state**: at a
regular target state separated at every `{33B}` pair of the extended word
co-spine, the leaf state read from the actual prefix state at every guarded
`{33B}` prefix node is separated at the leaf's own two atoms. -/
theorem actual_build_prefix_leaf_separatedB (output : PerLeafCore constants input)
    (leaf : Leaf output.word) (select : ℕ → Bool)
    (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (state : Definition73AllEdgeRealAssociatedVariables d (output.word.target leaf.1).incidence)
    (regular : ∀ atom, state ∈ (canonicalFamily (output.word.trace leaf.1).target_wellFormed
      atom).definition73RegularContactStateSet epsilon)
    (separated : ∀ pair ∈ thirtyThreeBPairs (outputCoSpineBCore output leaf select noTwo).2,
      SeparatedAt (output.word.target leaf.1).incidence d epsilon pair.1 pair.2 state)
    (n : ℕ) (guard : n < (refinePlanB select (outputMolecule output.word leaf)).length ∨ n = 0) :
    let R := actualBuildPrefixFreeRemainderB output leaf select noTwo n
    let read := actualBuildPrefixStateB output leaf select noTwo n d state
    ∀ (selection : Finset R.data.incidence.Atom)
      (piece : TwoSidedLeaf (Out R.data R.wf selection false)
        (generalCutOutputData_wellFormed R.data R.wf selection false))
      (free : CutTree (Out R.data R.wf selection true)
        (generalCutOutputData_wellFormed R.data R.wf selection true))
      (next : CoSpineB free),
      actualBuildPrefixSpineB output leaf select noTwo n =
          ⟨.cut selection free (.leaf _ _), .thirtyThreeB selection piece free next⟩ →
      SeparatedAt (Out R.data R.wf selection false).incidence d epsilon
        (TwoSidedLeaf.atomPair piece).1 (TwoSidedLeaf.atomPair piece).2
        (leafReader R.data R.wf selection d read) := by
  intro R read selection piece free next spineEq
  have facts := actual_build_prefix_separatedB output leaf select noTwo state regular separated
    n guard
  exact leafReader_separatedAt_of_spine_eq spineEq read facts.1 facts.2

/-- **(9.23) on the leaf cell, along the actual extended build prefix.** From
(9.23) on the leaf cell for the `{33B}` components of the word, at every
regular target state at which the cell test does not vanish: every guarded
prefix state is regular and separated at every `{33B}` pair of its prefix
spine, and at every `{33B}` prefix node the leaf state read from it is
separated at the leaf's own two atoms. -/
theorem actual_build_prefix_separated_of_cellB (output : PerLeafCore constants input)
    (sourceSchedule : source.molecule.data.incidence.Definition73AtomLinearization)
    (sourcePresentations : source.molecule.data.incidence.Definition73AtomBranchPresentationFamily)
    (Q : Definition73RealAssociatedVariables d source.molecule.data.incidence → ℝ≥0∞)
    (event : Set (Definition73RealAssociatedVariables d source.molecule.data.incidence))
    (separated : ThirtyThreeBSeparatedOnCellCore output sourceSchedule sourcePresentations Q event)
    (leaf : Leaf output.word) (select : ℕ → Bool)
    (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (state : Definition73AllEdgeRealAssociatedVariables d (output.word.target leaf.1).incidence)
    (regular : ∀ atom, state ∈ (canonicalFamily (output.word.trace leaf.1).target_wellFormed
      atom).definition73RegularContactStateSet epsilon)
    (nonzero : wordCellTest output.word input.full sourceSchedule sourcePresentations epsilon Q
      event leaf.1 leaf.2 state ≠ 0)
    (n : ℕ) (guard : n < (refinePlanB select (outputMolecule output.word leaf)).length ∨ n = 0) :
    let R := actualBuildPrefixFreeRemainderB output leaf select noTwo n
    let read := actualBuildPrefixStateB output leaf select noTwo n d state
    (∀ atom, read ∈ (canonicalFamily R.wf atom).definition73RegularContactStateSet epsilon) ∧
      (∀ pair ∈ thirtyThreeBPairs (actualBuildPrefixSpineB output leaf select noTwo n).2,
        SeparatedAt R.data.incidence d epsilon pair.1 pair.2 read) ∧
      ∀ (selection : Finset R.data.incidence.Atom)
        (piece : TwoSidedLeaf (Out R.data R.wf selection false)
          (generalCutOutputData_wellFormed R.data R.wf selection false))
        (free : CutTree (Out R.data R.wf selection true)
          (generalCutOutputData_wellFormed R.data R.wf selection true))
        (next : CoSpineB free),
        actualBuildPrefixSpineB output leaf select noTwo n =
            ⟨.cut selection free (.leaf _ _), .thirtyThreeB selection piece free next⟩ →
        SeparatedAt (Out R.data R.wf selection false).incidence d epsilon
          (TwoSidedLeaf.atomPair piece).1 (TwoSidedLeaf.atomPair piece).2
          (leafReader R.data R.wf selection d read) := by
  intro R read
  have targetSeparated := thirtyThreeBPairs_separated_of_components output leaf select noTwo
    state (separated leaf.1 leaf.2 state regular nonzero)
  have facts := actual_build_prefix_separatedB output leaf select noTwo state regular
    targetSeparated n guard
  exact ⟨facts.1, facts.2, actual_build_prefix_leaf_separatedB output leaf select noTwo state
    regular targetSeparated n guard⟩

end Output

end

end Boltzmann.Estimates.Section92ActualThirtyThreeBPrefixSeparation
