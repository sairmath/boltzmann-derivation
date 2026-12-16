module

public import Boltzmann.Estimates.Section92ActualCoveredWordTestB
public import Boltzmann.Estimates.MixedFixedRootCompositionThirtyThreeBCore

/-!
# The selected-atom machinery on the extended co-spine

The `{33B}`-carrying analog of the selected-atom layer of
`MixedFixedRootCompositionReorderStatement` and the word layer of
`...ReorderWordStatement`: `selectedAtomsB`, the head-first site order,
the owner-terminal `{3}` property, the owner injectivity, the
atom/terminal equivalences, and the source-side selected atoms and
clocks. A `thirtyThreeB` node contributes no selected site; its atoms are
read through the actual free-output decoder of its cut, exactly as a kept
node. No `NoThirtyThreeB` is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section92ActualSelectedAtomsB

open Classical Boltzmann.Molecule
open HardSphere.Proposition97Qualified
open MixedFixedRootComposition MixedFixedRootComposition.Blocks
open MixedFixedRootComposition.Reorder MixedFixedRootComposition.Reorder.Word
open MixedFixedRootComposition.ThirtyThreeB
open ActualProfileCutTree ActualCutTreeFinalComponentOrder
open ActualNativeKeptFreeReadback ActualGeneralFreeFullness
open ActualTerminalAtomPartition ActualTerminalCutClass ActualComponentCarrierPartition
open MoleculeData.GeneralCutComponents
open scoped BigOperators

noncomputable section

local notation "Out" data:max wf:max selection:max side:max =>
  generalCutOutputData data wf selection side

/-- The number of selected leaves of the extended co-spine. -/
def selectedCountB {data : MoleculeData} {wf : data.WellFormed} {tree : CutTree data wf}
    (spine : CoSpineB tree) : ℕ :=
  match spine with
  | .leaf _ _ => 0
  | .kept _ _ _ next => selectedCountB next
  | .thirtyThreeB _ _ _ next => selectedCountB next
  | .normalSelect _ _ _ next => selectedCountB next + 1
  | .collisionSelect _ _ _ _ _ next => selectedCountB next + 1

/-- The literal original atoms of the selected leaves of the extended
co-spine: each selected node contributes its own site, and the remaining
ones are read through the actual free-output atom decoder of every cut —
kept, `{33B}`, or selected. -/
def selectedAtomsB {data : MoleculeData} {wf : data.WellFormed} {tree : CutTree data wf}
    (spine : CoSpineB tree) : Finset data.incidence.Atom :=
  match spine with
  | .leaf _ _ => ∅
  | .kept selection _ _ next =>
      (selectedAtomsB next).map (P818.outputAtomEmbedding _ wf selection true)
  | .thirtyThreeB selection _ _ next =>
      (selectedAtomsB next).map (P818.outputAtomEmbedding _ wf selection true)
  | .normalSelect deletion _ _ next =>
      insert deletion.site.atom ((selectedAtomsB next).map
        (P818.outputAtomEmbedding _ deletion.sourceWellFormed
          (Finset.univ.erase deletion.site.atom) true))
  | .collisionSelect path site _ _ _ next =>
      insert site ((selectedAtomsB next).map
        (P818.outputAtomEmbedding _ path (Finset.univ.erase site) true))

private theorem site_not_mem_free (data : MoleculeData) (wf : data.WellFormed)
    (site : data.incidence.Atom)
    (atom : (Out data wf (Finset.univ.erase site) true).incidence.Atom) :
    P818.outputAtomEmbedding data wf (Finset.univ.erase site) true atom ≠ site := by
  have included := of_decide_eq_true
    (generalCutOutputAtomEquiv data wf (Finset.univ.erase site) true atom).property
  exact (Finset.mem_erase.mp included).1

private theorem site_not_mem_freeMap (data : MoleculeData) (wf : data.WellFormed)
    (site : data.incidence.Atom)
    (atoms : Finset (Out data wf (Finset.univ.erase site) true).incidence.Atom) :
    site ∉ atoms.map (P818.outputAtomEmbedding data wf (Finset.univ.erase site) true) := by
  intro member
  obtain ⟨atom, _member, same⟩ := Finset.mem_map.mp member
  exact site_not_mem_free data wf site atom same

theorem card_selectedAtomsB {data : MoleculeData} {wf : data.WellFormed} {tree : CutTree data wf}
    (spine : CoSpineB tree) :
    (selectedAtomsB spine).card = selectedCountB spine := by
  induction spine with
  | leaf _ _ => rfl
  | kept selection step free next ih =>
      simpa only [selectedAtomsB, selectedCountB, Finset.card_map] using ih
  | thirtyThreeB selection leaf free next ih =>
      simpa only [selectedAtomsB, selectedCountB, Finset.card_map] using ih
  | normalSelect deletion shape free next ih =>
      change (insert deletion.site.atom ((selectedAtomsB next).map
        (P818.outputAtomEmbedding _ deletion.sourceWellFormed
          (Finset.univ.erase deletion.site.atom) true))).card = selectedCountB next + 1
      rw [Finset.card_insert_of_notMem (site_not_mem_freeMap _ deletion.sourceWellFormed
        deletion.site.atom _), Finset.card_map, ih]
  | collisionSelect path site kind shape free next ih =>
      change (insert site ((selectedAtomsB next).map
        (P818.outputAtomEmbedding _ path (Finset.univ.erase site) true))).card =
          selectedCountB next + 1
      rw [Finset.card_insert_of_notMem (site_not_mem_freeMap _ path site _), Finset.card_map, ih]

/-- The site of every selected coordinate, head first: index zero is the
current selected site and the successors descend through the free decoder.
-/
def selectedAtomAtB {data : MoleculeData} {wf : data.WellFormed} {tree : CutTree data wf}
    (spine : CoSpineB tree) : Fin (selectedCountB spine) → data.incidence.Atom :=
  match spine with
  | .leaf _ _ => Fin.elim0
  | .kept selection _ _ next =>
      fun index => P818.outputAtomEmbedding _ wf selection true (selectedAtomAtB next index)
  | .thirtyThreeB selection _ _ next =>
      fun index => P818.outputAtomEmbedding _ wf selection true (selectedAtomAtB next index)
  | .normalSelect deletion _ _ next =>
      Fin.cons deletion.site.atom (fun index =>
        P818.outputAtomEmbedding _ deletion.sourceWellFormed
          (Finset.univ.erase deletion.site.atom) true (selectedAtomAtB next index))
  | .collisionSelect path site _ _ _ next =>
      Fin.cons site (fun index =>
        P818.outputAtomEmbedding _ path (Finset.univ.erase site) true (selectedAtomAtB next index))

theorem selectedAtomAt_memB {data : MoleculeData} {wf : data.WellFormed} {tree : CutTree data wf}
    (spine : CoSpineB tree) :
    ∀ index, selectedAtomAtB spine index ∈ selectedAtomsB spine := by
  induction spine with
  | leaf _ _ => intro index; exact Fin.elim0 index
  | kept selection step free next ih =>
      intro index
      exact Finset.mem_map.mpr ⟨selectedAtomAtB next index, ih index, rfl⟩
  | thirtyThreeB selection leaf free next ih =>
      intro index
      exact Finset.mem_map.mpr ⟨selectedAtomAtB next index, ih index, rfl⟩
  | normalSelect deletion shape free next ih =>
      intro index
      cases index using Fin.cases with
      | zero => exact Finset.mem_insert_self _ _
      | succ index =>
          exact Finset.mem_insert_of_mem
            (Finset.mem_map.mpr ⟨selectedAtomAtB next index, ih index, rfl⟩)
  | collisionSelect path site kind shape free next ih =>
      intro index
      cases index using Fin.cases with
      | zero => exact Finset.mem_insert_self _ _
      | succ index =>
          exact Finset.mem_insert_of_mem
            (Finset.mem_map.mpr ⟨selectedAtomAtB next index, ih index, rfl⟩)

theorem selectedAtomAt_injectiveB {data : MoleculeData} {wf : data.WellFormed} {tree : CutTree data wf}
    (spine : CoSpineB tree) :
    Function.Injective (selectedAtomAtB spine) := by
  induction spine with
  | leaf _ _ => intro index; exact Fin.elim0 index
  | @kept data wf selection step free next ih =>
      exact (P818.outputAtomEmbedding data wf selection true).injective.comp ih
  | @thirtyThreeB data wf selection leaf free next ih =>
      exact (P818.outputAtomEmbedding data wf selection true).injective.comp ih
  | @normalSelect source target deletion shape free next ih =>
      apply Fin.cons_injective_of_injective
      · rintro ⟨index, same⟩
        exact site_not_mem_free _ deletion.sourceWellFormed deletion.site.atom
          (selectedAtomAtB next index) same
      · exact (P818.outputAtomEmbedding source deletion.sourceWellFormed
          (Finset.univ.erase deletion.site.atom) true).injective.comp ih
  | @collisionSelect source path site kind shape free next ih =>
      apply Fin.cons_injective_of_injective
      · rintro ⟨index, same⟩
        exact site_not_mem_free _ path site (selectedAtomAtB next index) same
      · exact (P818.outputAtomEmbedding source path (Finset.univ.erase site) true).injective.comp
          ih

private theorem selectedAtomAt_exhaustsB {data : MoleculeData} {wf : data.WellFormed} {tree : CutTree data wf}
    (spine : CoSpineB tree) :
    ∀ atom ∈ selectedAtomsB spine, ∃ index, selectedAtomAtB spine index = atom := by
  induction spine with
  | leaf _ _ => intro atom member; exact False.elim (Finset.notMem_empty atom member)
  | @kept data wf selection step free next ih =>
      intro atom member
      obtain ⟨child, selected, same⟩ := Finset.mem_map.mp member
      obtain ⟨index, readback⟩ := ih child selected
      exact ⟨index, (congrArg (P818.outputAtomEmbedding data wf selection true) readback).trans
        same⟩
  | @thirtyThreeB data wf selection leaf free next ih =>
      intro atom member
      obtain ⟨child, selected, same⟩ := Finset.mem_map.mp member
      obtain ⟨index, readback⟩ := ih child selected
      exact ⟨index, (congrArg (P818.outputAtomEmbedding data wf selection true) readback).trans
        same⟩
  | @normalSelect source target deletion shape free next ih =>
      intro atom member
      rcases Finset.mem_insert.mp member with same | member
      · exact ⟨(0 : Fin (selectedCountB next + 1)), same.symm⟩
      · obtain ⟨child, selected, same⟩ := Finset.mem_map.mp member
        obtain ⟨index, readback⟩ := ih child selected
        exact ⟨index.succ, (congrArg (P818.outputAtomEmbedding source deletion.sourceWellFormed
          (Finset.univ.erase deletion.site.atom) true) readback).trans same⟩
  | @collisionSelect source path site kind shape free next ih =>
      intro atom member
      rcases Finset.mem_insert.mp member with same | member
      · exact ⟨(0 : Fin (selectedCountB next + 1)), same.symm⟩
      · obtain ⟨child, selected, same⟩ := Finset.mem_map.mp member
        obtain ⟨index, readback⟩ := ih child selected
        exact ⟨index.succ, (congrArg (P818.outputAtomEmbedding source path
          (Finset.univ.erase site) true) readback).trans same⟩

/-- The head-first site order as an equivalence onto the selected atoms. -/
def selectedAtomEquivB {data : MoleculeData} {wf : data.WellFormed} {tree : CutTree data wf}
    (spine : CoSpineB tree) :
    Fin (selectedCountB spine) ≃ ↥(selectedAtomsB spine) :=
  Equiv.ofBijective (fun index => ⟨selectedAtomAtB spine index, selectedAtomAt_memB spine index⟩)
    ⟨fun _ _ same => selectedAtomAt_injectiveB spine (congrArg Subtype.val same), by
      intro atom
      obtain ⟨index, same⟩ := selectedAtomAt_exhaustsB spine atom.val atom.property
      exact ⟨index, Subtype.ext same⟩⟩

theorem selectedAtomEquiv_applyB {data : MoleculeData} {wf : data.WellFormed} {tree : CutTree data wf}
    (spine : CoSpineB tree) (index : Fin (selectedCountB spine)) :
    (selectedAtomEquivB spine index).val = selectedAtomAtB spine index := rfl

/-! ## The actual terminals of the selected sites -/

private theorem leaf_owner_pieceIsThree (data : MoleculeData) (wf : data.WellFormed)
    (shape : data.incidence.PieceIsThree Finset.univ Finset.univ)
    (atom : data.incidence.Atom) :
    (terminalData (.leaf data wf) (terminalOfOriginalAtom (.leaf data wf) atom)).incidence.PieceIsThree
      Finset.univ Finset.univ :=
  ActualSmallTerminalThree.component_pieceIsThree data wf shape
    ((atomSigmaEquiv data wf).symm atom).1 ((atomSigmaEquiv data wf).symm atom).2

private theorem head_owner_pieceIsThree (data : MoleculeData) (wf : data.WellFormed)
    (site : data.incidence.Atom)
    (shape : (Out data wf (Finset.univ.erase site) false).incidence.PieceIsThree
      Finset.univ Finset.univ)
    (free : CutTree (Out data wf (Finset.univ.erase site) true)
      (generalCutOutputData_wellFormed data wf (Finset.univ.erase site) true)) :
    let fixed := CutTree.leaf (Out data wf (Finset.univ.erase site) false)
      (generalCutOutputData_wellFormed data wf (Finset.univ.erase site) false)
    (terminalData (.cut (Finset.univ.erase site) free fixed)
      (terminalOfOriginalAtom (.cut (Finset.univ.erase site) free fixed) site)).incidence.PieceIsThree
        Finset.univ Finset.univ := by
  let fixed := CutTree.leaf (Out data wf (Finset.univ.erase site) false)
    (generalCutOutputData_wellFormed data wf (Finset.univ.erase site) false)
  let atom := (generalCutOutputAtomEquiv data wf (Finset.univ.erase site) false).symm
    ⟨site, by simp⟩
  have decoded : (generalCutOutputAtomEquiv data wf (Finset.univ.erase site) false atom).val =
      site :=
    congrArg Subtype.val ((generalCutOutputAtomEquiv data wf
      (Finset.univ.erase site) false).apply_symm_apply ⟨site, by simp⟩)
  have owner : terminalOfOriginalAtom (.cut (Finset.univ.erase site) free fixed) site =
      Sum.inr (terminalOfOriginalAtom fixed atom) := by
    simpa only [decoded] using terminalOfOriginalAtom_inr (Finset.univ.erase site) free fixed atom
  dsimp only
  rw [owner]
  exact leaf_owner_pieceIsThree _ _ shape atom

private theorem freeMap_owner_pieceIsThree (data : MoleculeData) (wf : data.WellFormed)
    (selection : Finset data.incidence.Atom)
    (free : CutTree (Out data wf selection true)
      (generalCutOutputData_wellFormed data wf selection true))
    (fixed : CutTree (Out data wf selection false)
      (generalCutOutputData_wellFormed data wf selection false))
    (atoms : Finset (Out data wf selection true).incidence.Atom)
    (good : ∀ atom ∈ atoms,
      (terminalData free (terminalOfOriginalAtom free atom)).incidence.PieceIsThree
        Finset.univ Finset.univ) :
    ∀ atom ∈ atoms.map (P818.outputAtomEmbedding data wf selection true),
      (terminalData (.cut selection free fixed)
        (terminalOfOriginalAtom (.cut selection free fixed) atom)).incidence.PieceIsThree
          Finset.univ Finset.univ := by
  intro atom member
  obtain ⟨child, selected, same⟩ := Finset.mem_map.mp member
  change (generalCutOutputAtomEquiv data wf selection true child).val = atom at same
  subst atom
  rw [terminalOfOriginalAtom_inl]
  exact good child selected

/-- The actual terminal owning every selected site of the extended co-spine
is a single-atom `{3}`. -/
theorem selectedAtoms_owner_pieceIsThreeB {data : MoleculeData} {wf : data.WellFormed} {tree : CutTree data wf}
    (spine : CoSpineB tree) :
    ∀ atom ∈ selectedAtomsB spine,
      (terminalData tree (terminalOfOriginalAtom tree atom)).incidence.PieceIsThree
        Finset.univ Finset.univ := by
  induction spine with
  | leaf _ _ =>
      intro atom member
      exact False.elim (Finset.notMem_empty atom member)
  | @kept data wf selection step free next ih =>
      exact freeMap_owner_pieceIsThree data wf selection free _ _ ih
  | @thirtyThreeB data wf selection leaf free next ih =>
      exact freeMap_owner_pieceIsThree data wf selection free _ _ ih
  | @normalSelect source target deletion shape free next ih =>
      intro atom member
      rcases Finset.mem_insert.mp member with head | tail
      · subst atom
        exact head_owner_pieceIsThree _ deletion.sourceWellFormed deletion.site.atom shape free
      · exact freeMap_owner_pieceIsThree _ deletion.sourceWellFormed _ free _ _ ih atom tail
  | @collisionSelect source path site kind shape free next ih =>
      intro atom member
      rcases Finset.mem_insert.mp member with head | tail
      · subst atom
        exact head_owner_pieceIsThree _ path site shape free
      · exact freeMap_owner_pieceIsThree _ path _ free _ _ ih atom tail

/-- The actual terminals of the selected sites of the extended co-spine. -/
def selectedTerminalComponentsB {data : MoleculeData} {wf : data.WellFormed} {tree : CutTree data wf}
    (spine : CoSpineB tree) : Finset (TerminalComponent tree) :=
  (selectedAtomsB spine).image (terminalOfOriginalAtom tree)

theorem mem_selectedTerminalComponentsB {data : MoleculeData} {wf : data.WellFormed} {tree : CutTree data wf}
    (spine : CoSpineB tree)
    (terminal : TerminalComponent tree) :
    terminal ∈ selectedTerminalComponentsB spine ↔
      ∃ atom ∈ selectedAtomsB spine, terminalOfOriginalAtom tree atom = terminal :=
  Finset.mem_image

theorem selectedTerminalComponents_pieceIsThreeB {data : MoleculeData} {wf : data.WellFormed} {tree : CutTree data wf}
    (spine : CoSpineB tree)
    (terminal : TerminalComponent tree) (member : terminal ∈ selectedTerminalComponentsB spine) :
    (terminalData tree terminal).incidence.PieceIsThree Finset.univ Finset.univ := by
  obtain ⟨atom, selected, rfl⟩ := (mem_selectedTerminalComponentsB spine terminal).mp member
  exact selectedAtoms_owner_pieceIsThreeB spine atom selected

private theorem decoded_atom_eq_of_same_owner {data : MoleculeData} {wf : data.WellFormed}
    {tree : CutTree data wf}
    (terminal : TerminalComponent tree)
    (shape : (terminalData tree terminal).incidence.PieceIsThree Finset.univ Finset.univ)
    (first second : data.incidence.Atom)
    (firstOwner : terminalOfOriginalAtom tree first = terminal)
    (secondOwner : terminalOfOriginalAtom tree second = terminal) : first = second := by
  obtain ⟨atom, allAtoms, _degree⟩ := shape
  have onlyAtom (other : (terminalData tree terminal).incidence.Atom) : other = atom := by
    have member := Finset.mem_univ other
    rw [allAtoms] at member
    exact Finset.mem_singleton.mp member
  obtain ⟨⟨firstTerminal, firstAtom⟩, rfl⟩ := (terminalAtomSigmaEquiv tree).surjective first
  obtain ⟨⟨secondTerminal, secondAtom⟩, rfl⟩ := (terminalAtomSigmaEquiv tree).surjective second
  rw [terminalOfOriginalAtom_sigma] at firstOwner secondOwner
  subst firstTerminal
  subst secondTerminal
  rw [onlyAtom firstAtom, onlyAtom secondAtom]

theorem terminalOfOriginalAtom_injOn_selectedAtomsB {data : MoleculeData} {wf : data.WellFormed} {tree : CutTree data wf}
    (spine : CoSpineB tree) :
    Set.InjOn (terminalOfOriginalAtom tree) (selectedAtomsB spine) := by
  intro first firstSelected second _secondSelected same
  exact decoded_atom_eq_of_same_owner (terminalOfOriginalAtom tree first)
    (selectedAtoms_owner_pieceIsThreeB spine first firstSelected) first second rfl same.symm

theorem card_selectedTerminalComponentsB {data : MoleculeData} {wf : data.WellFormed} {tree : CutTree data wf}
    (spine : CoSpineB tree) :
    (selectedTerminalComponentsB spine).card = selectedCountB spine := by
  rw [selectedTerminalComponentsB,
    Finset.card_image_of_injOn (terminalOfOriginalAtom_injOn_selectedAtomsB spine),
    card_selectedAtomsB]

/-- Selected atoms and their actual terminals, by the literal owner map. -/
def selectedAtomTerminalEquivB {data : MoleculeData} {wf : data.WellFormed} {tree : CutTree data wf}
    (spine : CoSpineB tree) :
    ↥(selectedAtomsB spine) ≃ ↥(selectedTerminalComponentsB spine) :=
  Equiv.ofBijective
    (fun atom => ⟨terminalOfOriginalAtom tree atom.val,
      Finset.mem_image.mpr ⟨atom.val, atom.property, rfl⟩⟩)
    ⟨by
      intro first second same
      apply Subtype.ext
      exact terminalOfOriginalAtom_injOn_selectedAtomsB spine first.property second.property
        (congrArg Subtype.val same),
     by
      intro terminal
      obtain ⟨atom, selected, owner⟩ :=
        (mem_selectedTerminalComponentsB spine terminal.val).mp terminal.property
      exact ⟨⟨atom, selected⟩, Subtype.ext owner⟩⟩

theorem selectedAtomTerminalEquiv_applyB {data : MoleculeData} {wf : data.WellFormed} {tree : CutTree data wf}
    (spine : CoSpineB tree)
    (atom : ↥(selectedAtomsB spine)) :
    (selectedAtomTerminalEquivB spine atom).val = terminalOfOriginalAtom tree atom.val := rfl

/-- Head-first selected coordinates named by their actual terminals. -/
def selectedTerminalEquivB {data : MoleculeData} {wf : data.WellFormed} {tree : CutTree data wf}
    (spine : CoSpineB tree) :
    Fin (selectedCountB spine) ≃ ↥(selectedTerminalComponentsB spine) :=
  (selectedAtomEquivB spine).trans (selectedAtomTerminalEquivB spine)

theorem selectedTerminalEquiv_applyB {data : MoleculeData} {wf : data.WellFormed} {tree : CutTree data wf}
    (spine : CoSpineB tree)
    (index : Fin (selectedCountB spine)) :
    (selectedTerminalEquivB spine index).val =
      terminalOfOriginalAtom tree (selectedAtomAtB spine index) := rfl

/-! ## The source-side selected atoms and clocks -/

variable {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}
  {constants : Constants} {input : QualifiedSourceInput source family d epsilon}

/-- The selected atoms read as atoms of the ORIGINAL source, on the
extended co-spine. -/
def sourceSelectedAtomsB (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments) :
    Finset source.molecule.data.incidence.Atom :=
  (selectedAtomsB (outputCoSpineBCore output leaf select noTwo).2).map
    (output.word.trace leaf.1).retainedAtomEmbedding

/-- Selected target atoms and their retained source atoms, on the extended
co-spine. -/
def sourceSelectedEquivB (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments) :
    ↥(selectedAtomsB (outputCoSpineBCore output leaf select noTwo).2) ≃
      ↥(sourceSelectedAtomsB output leaf select noTwo) :=
  Equiv.ofBijective
    (fun atom => ⟨(output.word.trace leaf.1).retainedAtomEmbedding atom.val,
      Finset.mem_map_of_mem _ atom.property⟩)
    ⟨fun _ _ same => Subtype.ext
        ((output.word.trace leaf.1).retainedAtomEmbedding.injective (congrArg Subtype.val same)),
      fun atom => by
        obtain ⟨original, member, same⟩ := Finset.mem_map.mp atom.property
        exact ⟨⟨original, member⟩, Subtype.ext same⟩⟩

private theorem mem_of_mem_sdiff_sdiff {α : Type*} [Fintype α] [DecidableEq α]
    {S : Finset α} {atom : α}
    (member : atom ∈ (Finset.univ : Finset α) \ (Finset.univ \ S)) : atom ∈ S := by
  by_contra absent
  exact (Finset.mem_sdiff.mp member).2 (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, absent⟩)

/-- The selected SOURCE clocks of terminal-named times, indexed as the
retained coordinates of the source's projected clock domain, on the
extended co-spine. -/
def wordSelectedClocksB (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (time : ↥(selectedTerminalComponentsB (outputCoSpineBCore output leaf select noTwo).2) → ℝ) :
    ↥((Finset.univ : Finset source.molecule.data.incidence.Atom) \
      (Finset.univ \ sourceSelectedAtomsB output leaf select noTwo)) → ℝ :=
  fun atom => time (selectedAtomTerminalEquivB (outputCoSpineBCore output leaf select noTwo).2
    ((sourceSelectedEquivB output leaf select noTwo).symm
      ⟨atom.val, mem_of_mem_sdiff_sdiff atom.property⟩))

end

end Boltzmann.Estimates.Section92ActualSelectedAtomsB
