module

public import Boltzmann.Molecule.MixedFixedRootCompositionBlocks
public import Boltzmann.Molecule.MixedFixedRootCompositionThirtyThreeBSpine
public import Boltzmann.Estimates.MixedFixedRootCompositionThirtyThreeBLeafShapes

/-!
# Refined co-spine blocks with `{33B}` blocks, III: one extended node per block

Locked arXiv:2408.07818v3, Definitions 8.3 and 8.11 (printed pp. 68–71),
Definition 3.10 (O-deletion), Proposition 9.3 with its `{33B}` case (2)
(pp. 78–82), and Proposition 10.4(2) (p. 96).

`peelNodeB R B rest …` cuts the block `B` off the current full remainder `R`
AS FIXED (all earlier blocks `rest` stay free) and returns the node of the
extended co-spine `CoSpineB` whose leaf is that fixed output.

* `{2}`, `{3}`, degree-4 blocks: exactly the nodes of `peelNode`
  (`MixedFixedRootCompositionBlocksSteps`), now as `CoSpineB` nodes
  (`PeelNodeB.ofKept`, `twoCNodeB`, `twoONodeB`, `threeCNodeB`, `threeONodeB`,
  `isolatedNodeB`), with the same existing shape lemmas.
* `{33B}` block: the node `CoSpineB.thirtyThreeB sel leaf`, where `sel` is the
  set of remainder atoms outside the block and `leaf = leafOfThirtyThreeB …`
  is the serial or nonserial geometry of the SAME actual fixed output
  (`MixedFixedRootCompositionThirtyThreeBLeafShapes`).

`peelNodeB_selection` reads back the actual selection: exactly the remainder
atoms outside the block, so the fixed leaf has exactly the block's atoms.

## Nonclaims

The `{33B}` node needs the target's `NoTwoOvSegments` (a `{33B}` pair with two
parallel bonds has no two-sided leaf geometry). No analytic statement is made
in this file.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MixedFixedRootComposition.Blocks

open MoleculeData.GeneralCutComponents ActualGeneralFreeFullness ActualProfileCutTree
open ActualProfileCutTree.P818 ActualNativeFreeSpine
open RawIncidence RawIncidence.OvSegment.AffectedSegmentPorts
open ThirtyThreeB (CoSpineB TwoSidedLeaf)

attribute [local instance] Classical.propDecidable

noncomputable section

local notation "Out" data:max wf:max selection:max side:max =>
  generalCutOutputData data wf selection side

/-! ## Extended peel nodes -/

/-- A node of the extended co-spine peeling one block: its actual selection
(the atoms that stay free) and the node constructor over every
continuation. -/
structure PeelNodeB (R : MoleculeData) (wf : R.WellFormed) where
  selection : Finset R.incidence.Atom
  node : (free : CutTree (Out R wf selection true)
      (generalCutOutputData_wellFormed R wf selection true)) → CoSpineB free →
    CoSpineB (CutTree.cut (data := R) (wellFormed := wf) selection free
      (.leaf _ (generalCutOutputData_wellFormed R wf selection false)))

/-- A kept node. -/
def PeelNodeB.ofKept {R : MoleculeData} {wf : R.WellFormed}
    (selection : Finset R.incidence.Atom) (step : KeptStep R wf selection) : PeelNodeB R wf :=
  ⟨selection, fun free next => .kept selection step free next⟩

/-- **C `{2}` node**, as `twoCNode`. -/
def twoCNodeB (R : MoleculeData) (wf : R.WellFormed) (s : R.incidence.Atom)
    (kind : R.incidence.atomKind s = .C)
    (shape : (Out R wf (Finset.univ.erase s) false).incidence.PieceIsTwo Finset.univ
      Finset.univ) : PeelNodeB R wf :=
  PeelNodeB.ofKept (Finset.univ.erase s)
    (.twoC s kind shape (twoCSide R wf s) (by
      intro edge
      have h := twoC_sideShape R wf s kind shape edge
      revert h
      cases twoCSide R wf s <;> exact id))

/-- **O `{2}` node** at the canonical O-deletion, as `twoONode`. -/
def twoONodeB (R : MoleculeData) (wf : R.WellFormed) (full : R.IsFull) (s : R.incidence.Atom)
    (hO : R.incidence.atomKind s = .O)
    (shape : ∀ s' : R.incidence.Atom, s' = s →
      (Out R wf (Finset.univ.erase s') false).incidence.PieceIsTwo Finset.univ
        Finset.univ) : PeelNodeB R wf :=
  let deletion := (siteDeletion R wf full s hO).deletion
  let leafShape := shape deletion.site.atom (siteDeletion_atom R wf full s hO)
  let F := (Out R wf (Finset.univ.erase deletion.site.atom) false).incidence
  if same : (∀ edge : F.Edge, edge ∈ F.fixedEndEdges ↔ F.IsBottomEnd edge) ∨
      (∀ edge : F.Edge, edge ∈ F.fixedEndEdges ↔ F.IsTopEnd edge) then
    PeelNodeB.ofKept _ (.sameSideTwo deletion leafShape same)
  else
    have mixed : ∃ upper lower : F.Port, F.portSide upper = .top ∧
        F.portSide lower = .bottom ∧
        F.edgeForm (F.portEdge upper) = .nonemptyEnd .fixed ∧
        F.edgeForm (F.portEdge lower) = .nonemptyEnd .fixed := by
      rcases fixedLeaf_two_sides R wf deletion.site.atom leafShape with h | h | h
      · exact absurd (Or.inl h) same
      · exact absurd (Or.inr h) same
      · exact h
    let upper := Classical.choose mixed
    let lower := Classical.choose (Classical.choose_spec mixed)
    have spec := Classical.choose_spec (Classical.choose_spec mixed)
    PeelNodeB.ofKept _ (.mixedTwo deletion leafShape upper lower spec.1 spec.2.1 spec.2.2.1
      spec.2.2.2)

/-- **C `{3}` node**, kept with a top-first/bottom-last geometry or selected,
as `threeCNode`. -/
def threeCNodeB (R : MoleculeData) (wf : R.WellFormed) (full : R.IsFull) (s : R.incidence.Atom)
    (kind : R.incidence.atomKind s = .C)
    (shape : (Out R wf (Finset.univ.erase s) false).incidence.PieceIsThree Finset.univ
      Finset.univ) (select : Bool) : PeelNodeB R wf :=
  if select then
    ⟨Finset.univ.erase s, fun free next => .collisionSelect wf s kind shape free next⟩
  else
    PeelNodeB.ofKept _ (.normalC s kind shape
      (Classical.choice (exists_collisionGeometry R wf s full kind shape)))

/-- **O `{3}` node** at the canonical O-deletion, kept or selected, as
`threeONode`. -/
def threeONodeB (R : MoleculeData) (wf : R.WellFormed) (full : R.IsFull) (s : R.incidence.Atom)
    (hO : R.incidence.atomKind s = .O)
    (shape : ∀ s' : R.incidence.Atom, s' = s →
      (Out R wf (Finset.univ.erase s') false).incidence.PieceIsThree Finset.univ
        Finset.univ) (select : Bool) : PeelNodeB R wf :=
  let deletion := (siteDeletion R wf full s hO).deletion
  let leafShape := shape deletion.site.atom (siteDeletion_atom R wf full s hO)
  if select then
    ⟨Finset.univ.erase deletion.site.atom,
      fun free next => .normalSelect deletion leafShape free next⟩
  else
    PeelNodeB.ofKept _ (.normalThree deletion leafShape)

theorem twoCNodeB_selection (R : MoleculeData) (wf : R.WellFormed) (s : R.incidence.Atom)
    (kind : R.incidence.atomKind s = .C)
    (shape : (Out R wf (Finset.univ.erase s) false).incidence.PieceIsTwo Finset.univ
      Finset.univ) :
    (twoCNodeB R wf s kind shape).selection = Finset.univ.erase s := rfl

theorem twoONodeB_selection (R : MoleculeData) (wf : R.WellFormed) (full : R.IsFull)
    (s : R.incidence.Atom) (hO : R.incidence.atomKind s = .O)
    (shape : ∀ s' : R.incidence.Atom, s' = s →
      (Out R wf (Finset.univ.erase s') false).incidence.PieceIsTwo Finset.univ
        Finset.univ) :
    (twoONodeB R wf full s hO shape).selection = Finset.univ.erase s := by
  unfold twoONodeB
  dsimp only
  split_ifs
  · exact congrArg Finset.univ.erase (siteDeletion_atom R wf full s hO)
  · exact congrArg Finset.univ.erase (siteDeletion_atom R wf full s hO)

theorem threeCNodeB_selection (R : MoleculeData) (wf : R.WellFormed) (full : R.IsFull)
    (s : R.incidence.Atom) (kind : R.incidence.atomKind s = .C)
    (shape : (Out R wf (Finset.univ.erase s) false).incidence.PieceIsThree Finset.univ
      Finset.univ) (select : Bool) :
    (threeCNodeB R wf full s kind shape select).selection = Finset.univ.erase s := by
  unfold threeCNodeB
  split_ifs <;> rfl

theorem threeONodeB_selection (R : MoleculeData) (wf : R.WellFormed) (full : R.IsFull)
    (s : R.incidence.Atom) (hO : R.incidence.atomKind s = .O)
    (shape : ∀ s' : R.incidence.Atom, s' = s →
      (Out R wf (Finset.univ.erase s') false).incidence.PieceIsThree Finset.univ
        Finset.univ) (select : Bool) :
    (threeONodeB R wf full s hO shape select).selection = Finset.univ.erase s := by
  unfold threeONodeB
  dsimp only
  split_ifs
  · exact congrArg Finset.univ.erase (siteDeletion_atom R wf full s hO)
  · exact congrArg Finset.univ.erase (siteDeletion_atom R wf full s hO)

/-! ## Peeling a block off a remainder -/

variable {T : MoleculeData}

/-- The chosen remainder atom of a singleton block. -/
def blockAtomB (R : FreeRemainder T) {B : BlockB T.incidence} {rest : Finset T.incidence.Atom}
    {x : T.incidence.Atom} (hB : B.atoms = {x})
    (image : ∀ y, y ∈ B.atoms ∪ rest ↔ y ∈ Set.range R.atom) : R.data.incidence.Atom :=
  Classical.choose ((image x).mp (by rw [hB]; simp))

theorem blockAtomB_spec (R : FreeRemainder T) {B : BlockB T.incidence}
    {rest : Finset T.incidence.Atom} {x : T.incidence.Atom} (hB : B.atoms = {x})
    (image : ∀ y, y ∈ B.atoms ∪ rest ↔ y ∈ Set.range R.atom) :
    R.atom (blockAtomB R hB image) = x :=
  Classical.choose_spec ((image x).mp (by rw [hB]; simp))

/-- The two-block validity, unfolded. -/
def TwoValidB (B : BlockB T.incidence) (rest : Finset T.incidence.Atom) : Prop :=
  ∃ x, B.atoms = {x} ∧ T.incidence.degreeIn (Finset.univ \ rest) x = 2 ∧
    (T.incidence.atomKind x = .C → ∃ s : Side,
      ∀ p ∈ T.incidence.fixedPortsIn (Finset.univ \ rest) x, T.incidence.portSide p = s)

/-- The three-block validity, unfolded. -/
def ThreeValidB (B : BlockB T.incidence) (rest : Finset T.incidence.Atom) : Prop :=
  ∃ x, B.atoms = {x} ∧ T.incidence.degreeIn (Finset.univ \ rest) x = 3

/-- **Peel a `{2}` block**, as `twoNode`. -/
def twoNodeB (twf : T.WellFormed) (R : FreeRemainder T) (B : BlockB T.incidence)
    (rest : Finset T.incidence.Atom) (v : TwoValidB B rest) (disjoint : Disjoint B.atoms rest)
    (image : ∀ y, y ∈ B.atoms ∪ rest ↔ y ∈ Set.range R.atom) : PeelNodeB R.data R.wf :=
  let x := Classical.choose v
  have hx := Classical.choose_spec v
  let s := blockAtomB R hx.1 image
  have hs : R.atom s = x := blockAtomB_spec R hx.1 image
  have shapeAt : ∀ s' : R.data.incidence.Atom, s' = s →
      (Out R.data R.wf (Finset.univ.erase s') false).incidence.PieceIsTwo Finset.univ
        Finset.univ := by
    intro s' hs'
    rw [hs']
    obtain ⟨notRest, image'⟩ := singleton_context R hx.1 disjoint image hs
    exact (fixedLeaf_shapes R.data R.wf (R.data.incidence.isRegular_of_isFull R.full) s).1
      (remainder_pieceIsTwo twf R rest s notRest image' (by rw [hs]; exact hx.2.1)
        (by rw [hs]; exact hx.2.2))
  if hC : R.data.incidence.atomKind s = .C then
    twoCNodeB R.data R.wf s hC (shapeAt s rfl)
  else
    twoONodeB R.data R.wf R.full s (by
      cases h : R.data.incidence.atomKind s with
      | O => rfl
      | C => exact absurd h hC) shapeAt

/-- **Peel a `{3}` block**, as `threeNode`. -/
def threeNodeB (R : FreeRemainder T) (B : BlockB T.incidence)
    (rest : Finset T.incidence.Atom) (v : ThreeValidB B rest) (disjoint : Disjoint B.atoms rest)
    (image : ∀ y, y ∈ B.atoms ∪ rest ↔ y ∈ Set.range R.atom) : PeelNodeB R.data R.wf :=
  let x := Classical.choose v
  have hx := Classical.choose_spec v
  let s := blockAtomB R hx.1 image
  have hs : R.atom s = x := blockAtomB_spec R hx.1 image
  have shapeAt : ∀ s' : R.data.incidence.Atom, s' = s →
      (Out R.data R.wf (Finset.univ.erase s') false).incidence.PieceIsThree Finset.univ
        Finset.univ := by
    intro s' hs'
    rw [hs']
    obtain ⟨notRest, image'⟩ := singleton_context R hx.1 disjoint image hs
    exact (fixedLeaf_shapes R.data R.wf (R.data.incidence.isRegular_of_isFull R.full) s).2
      (remainder_pieceIsThree R rest s notRest image' (by rw [hs]; exact hx.2))
  if hC : R.data.incidence.atomKind s = .C then
    threeCNodeB R.data R.wf R.full s hC (shapeAt s rfl) B.select
  else
    threeONodeB R.data R.wf R.full s (by
      cases h : R.data.incidence.atomKind s with
      | O => rfl
      | C => exact absurd h hC) shapeAt B.select

/-- **Peel a degree-4 block** without affected segments, as `isolatedNode`. -/
def isolatedNodeB (twf : T.WellFormed) (R : FreeRemainder T) (B : BlockB T.incidence)
    (rest : Finset T.incidence.Atom)
    (four : ∀ x ∈ B.atoms, T.incidence.degreeIn (Finset.univ \ rest) x = 4)
    (disjoint : Disjoint B.atoms rest)
    (image : ∀ y, y ∈ B.atoms ∪ rest ↔ y ∈ Set.range R.atom) : PeelNodeB R.data R.wf :=
  PeelNodeB.ofKept _ (.isolated (Finset.univ.filter (fun a => R.atom a ∉ B.atoms))
    (R.isEmpty_affected_of_four B.atoms rest twf four disjoint image))

/-- **The actual `{33B}` leaf of a block**: the serial or nonserial geometry
of the actual fixed output of the block, with the actual selection. -/
def leafOfThirtyThreeB (twf : T.WellFormed) (treg : T.incidence.IsRegular)
    (noTwo : T.incidence.NoTwoOvSegments) (R : FreeRemainder T) (B : BlockB T.incidence)
    (rest : Finset T.incidence.Atom) (v : ThirtyThreeBValid B rest)
    (disjoint : Disjoint B.atoms rest)
    (image : ∀ y, y ∈ B.atoms ∪ rest ↔ y ∈ Set.range R.atom) :
    TwoSidedLeaf (Out R.data R.wf (Finset.univ.filter (fun a => R.atom a ∉ B.atoms)) false)
      (generalCutOutputData_wellFormed R.data R.wf
        (Finset.univ.filter (fun a => R.atom a ∉ B.atoms)) false) :=
  match leafGeometryOfThirtyThreeB twf treg noTwo R B rest v disjoint image with
  | .inl g => .serial g
  | .inr g => .nonserial g

/-- **Peel a `{33B}` block**: the extended node whose fixed leaf is the actual
two-sided `{33B}` leaf. -/
def thirtyThreeBNode (twf : T.WellFormed) (treg : T.incidence.IsRegular)
    (noTwo : T.incidence.NoTwoOvSegments) (R : FreeRemainder T) (B : BlockB T.incidence)
    (rest : Finset T.incidence.Atom) (v : ThirtyThreeBValid B rest)
    (disjoint : Disjoint B.atoms rest)
    (image : ∀ y, y ∈ B.atoms ∪ rest ↔ y ∈ Set.range R.atom) : PeelNodeB R.data R.wf :=
  ⟨Finset.univ.filter (fun a => R.atom a ∉ B.atoms), fun free next =>
    .thirtyThreeB _ (leafOfThirtyThreeB twf treg noTwo R B rest v disjoint image) free next⟩

/-- **The extended node of one block**, by its tag. -/
def peelNodeOfTagB (twf : T.WellFormed) (treg : T.incidence.IsRegular)
    (noTwo : T.incidence.NoTwoOvSegments) (R : FreeRemainder T) (B : BlockB T.incidence)
    (rest : Finset T.incidence.Atom) :
    (tag : TagB) → B.tag = tag → B.Valid (Finset.univ \ rest) → Disjoint B.atoms rest →
      (∀ y, y ∈ B.atoms ∪ rest ↔ y ∈ Set.range R.atom) → PeelNodeB R.data R.wf
  | .two, htag, valid, disjoint, image =>
      twoNodeB twf R B rest (by unfold BlockB.Valid at valid; rw [htag] at valid; exact valid)
        disjoint image
  | .three, htag, valid, disjoint, image =>
      threeNodeB R B rest (by unfold BlockB.Valid at valid; rw [htag] at valid; exact valid)
        disjoint image
  | .isolated, htag, valid, disjoint, image =>
      isolatedNodeB twf R B rest
        (by unfold BlockB.Valid at valid; rw [htag] at valid; exact valid.2) disjoint image
  | .thirtyThreeB, htag, valid, disjoint, image =>
      thirtyThreeBNode twf treg noTwo R B rest (thirtyThreeBValid_of_valid htag valid)
        disjoint image

/-- The extended node of one block. -/
def peelNodeB (twf : T.WellFormed) (treg : T.incidence.IsRegular)
    (noTwo : T.incidence.NoTwoOvSegments) (R : FreeRemainder T) (B : BlockB T.incidence)
    (rest : Finset T.incidence.Atom) (valid : B.Valid (Finset.univ \ rest))
    (disjoint : Disjoint B.atoms rest)
    (image : ∀ y, y ∈ B.atoms ∪ rest ↔ y ∈ Set.range R.atom) : PeelNodeB R.data R.wf :=
  peelNodeOfTagB twf treg noTwo R B rest B.tag rfl valid disjoint image

/-! ## Readback of the selection -/

theorem twoNodeB_selection (twf : T.WellFormed) (R : FreeRemainder T) (B : BlockB T.incidence)
    (rest : Finset T.incidence.Atom) (v : TwoValidB B rest) (disjoint : Disjoint B.atoms rest)
    (image : ∀ y, y ∈ B.atoms ∪ rest ↔ y ∈ Set.range R.atom) :
    (twoNodeB twf R B rest v disjoint image).selection =
      Finset.univ.filter (fun a => R.atom a ∉ B.atoms) := by
  unfold twoNodeB
  dsimp only
  split_ifs
  · rw [twoCNodeB_selection]
    exact erase_eq_filter R (Classical.choose_spec v).1
      (blockAtomB_spec R (Classical.choose_spec v).1 image)
  · rw [twoONodeB_selection]
    exact erase_eq_filter R (Classical.choose_spec v).1
      (blockAtomB_spec R (Classical.choose_spec v).1 image)

theorem threeNodeB_selection (R : FreeRemainder T) (B : BlockB T.incidence)
    (rest : Finset T.incidence.Atom) (v : ThreeValidB B rest) (disjoint : Disjoint B.atoms rest)
    (image : ∀ y, y ∈ B.atoms ∪ rest ↔ y ∈ Set.range R.atom) :
    (threeNodeB R B rest v disjoint image).selection =
      Finset.univ.filter (fun a => R.atom a ∉ B.atoms) := by
  unfold threeNodeB
  dsimp only
  split_ifs
  · rw [threeCNodeB_selection]
    exact erase_eq_filter R (Classical.choose_spec v).1
      (blockAtomB_spec R (Classical.choose_spec v).1 image)
  · rw [threeONodeB_selection]
    exact erase_eq_filter R (Classical.choose_spec v).1
      (blockAtomB_spec R (Classical.choose_spec v).1 image)

/-- **Selection readback.** The node keeps free exactly the remainder atoms
outside the block, so its fixed leaf has exactly the block's atoms. -/
theorem peelNodeB_selection (twf : T.WellFormed) (treg : T.incidence.IsRegular)
    (noTwo : T.incidence.NoTwoOvSegments) (R : FreeRemainder T) (B : BlockB T.incidence)
    (rest : Finset T.incidence.Atom) (valid : B.Valid (Finset.univ \ rest))
    (disjoint : Disjoint B.atoms rest)
    (image : ∀ y, y ∈ B.atoms ∪ rest ↔ y ∈ Set.range R.atom) :
    (peelNodeB twf treg noTwo R B rest valid disjoint image).selection =
      Finset.univ.filter (fun a => R.atom a ∉ B.atoms) := by
  have key : ∀ (tag : TagB) (htag : B.tag = tag),
      (peelNodeOfTagB twf treg noTwo R B rest tag htag valid disjoint image).selection =
        Finset.univ.filter (fun a => R.atom a ∉ B.atoms) := by
    intro tag htag
    cases tag with
    | two => exact twoNodeB_selection twf R B rest _ disjoint image
    | three => exact threeNodeB_selection R B rest _ disjoint image
    | isolated => rfl
    | thirtyThreeB => rfl
  exact key B.tag rfl

/-! ## The kind of each extended node -/

/-- The block kind served by a kept leaf kind. -/
def keptTagB {data : MoleculeData} {wf : data.WellFormed}
    {selection : Finset data.incidence.Atom} : KeptStep data wf selection → TagB
  | .normalThree _ _ => .three
  | .sameSideTwo _ _ _ => .two
  | .mixedTwo _ _ _ _ _ _ _ _ => .two
  | .normalC _ _ _ _ => .three
  | .twoC _ _ _ _ _ => .two
  | .isolated _ _ => .isolated

/-- **Kind readback.** An unselected block is peeled by one kept leaf whose
kind serves the block's tag (`{2}` by `twoC`, `sameSideTwo` or `mixedTwo`;
`{3}` by `normalThree` or `normalC`; degree-4 blocks by `isolated`), except a
`{33B}` block, which is peeled by a `thirtyThreeB` node over the actual
selection whose fixed leaf has exactly the block's atoms. -/
theorem peelNodeB_kept (twf : T.WellFormed) (treg : T.incidence.IsRegular)
    (noTwo : T.incidence.NoTwoOvSegments) (R : FreeRemainder T) (B : BlockB T.incidence)
    (rest : Finset T.incidence.Atom) (valid : B.Valid (Finset.univ \ rest))
    (disjoint : Disjoint B.atoms rest)
    (image : ∀ y, y ∈ B.atoms ∪ rest ↔ y ∈ Set.range R.atom)
    (unselected : B.select = false) :
    (B.tag ≠ .thirtyThreeB →
      ∃ (selection : Finset R.data.incidence.Atom) (step : KeptStep R.data R.wf selection),
        keptTagB step = B.tag ∧
          peelNodeB twf treg noTwo R B rest valid disjoint image =
            PeelNodeB.ofKept selection step) ∧
    (B.tag = .thirtyThreeB →
      ∃ leaf : TwoSidedLeaf
          (Out R.data R.wf (Finset.univ.filter (fun a => R.atom a ∉ B.atoms)) false)
          (generalCutOutputData_wellFormed R.data R.wf
            (Finset.univ.filter (fun a => R.atom a ∉ B.atoms)) false),
        peelNodeB twf treg noTwo R B rest valid disjoint image =
          ⟨Finset.univ.filter (fun a => R.atom a ∉ B.atoms),
            fun free next => .thirtyThreeB _ leaf free next⟩ ∧
        ((Finset.univ : Finset (Out R.data R.wf
            (Finset.univ.filter (fun a => R.atom a ∉ B.atoms)) false).incidence.Atom).map
          (outputAtomEmbedding R.data R.wf
            (Finset.univ.filter (fun a => R.atom a ∉ B.atoms)) false)).map R.atom =
          B.atoms) := by
  have key : ∀ (tag : TagB) (htag : B.tag = tag),
      (tag ≠ .thirtyThreeB →
        ∃ (selection : Finset R.data.incidence.Atom) (step : KeptStep R.data R.wf selection),
          keptTagB step = tag ∧
            peelNodeOfTagB twf treg noTwo R B rest tag htag valid disjoint image =
              PeelNodeB.ofKept selection step) ∧
      (tag = .thirtyThreeB →
        ∃ leaf : TwoSidedLeaf
            (Out R.data R.wf (Finset.univ.filter (fun a => R.atom a ∉ B.atoms)) false)
            (generalCutOutputData_wellFormed R.data R.wf
              (Finset.univ.filter (fun a => R.atom a ∉ B.atoms)) false),
          peelNodeOfTagB twf treg noTwo R B rest tag htag valid disjoint image =
            ⟨Finset.univ.filter (fun a => R.atom a ∉ B.atoms),
              fun free next => .thirtyThreeB _ leaf free next⟩) := by
    intro tag htag
    cases tag with
    | two =>
        refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
        simp only [peelNodeOfTagB, twoNodeB]
        split_ifs
        · exact ⟨_, _, rfl, rfl⟩
        · unfold twoONodeB
          dsimp only
          split_ifs
          · exact ⟨_, _, rfl, rfl⟩
          · exact ⟨_, _, rfl, rfl⟩
    | three =>
        refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
        simp only [peelNodeOfTagB, threeNodeB]
        split_ifs
        · unfold threeCNodeB
          rw [unselected]
          exact ⟨_, _, rfl, rfl⟩
        · unfold threeONodeB
          dsimp only
          rw [unselected]
          exact ⟨_, _, rfl, rfl⟩
    | isolated => exact ⟨fun _ => ⟨_, _, rfl, rfl⟩, fun h => absurd h (by decide)⟩
    | thirtyThreeB => exact ⟨fun h => absurd rfl h, fun _ => ⟨_, rfl⟩⟩
  refine ⟨(key B.tag rfl).1, fun htag => ?_⟩
  obtain ⟨leaf, hleaf⟩ := (key B.tag rfl).2 htag
  exact ⟨leaf, hleaf, fixedLeaf_atoms R B.atoms
    (fun x hx => (image x).mp (Finset.mem_union_left _ hx))⟩

end

end Boltzmann.Molecule.MixedFixedRootComposition.Blocks
