module

public import Boltzmann.Molecule.ActualMixedSelectedSpine
public import Boltzmann.Molecule.ActualThreeOriginalAtomReadback
public import Boltzmann.Molecule.ActualSingleFixedComponentPresentation
public import Boltzmann.Molecule.Section15ComponentQualification
public import Boltzmann.Molecule.ActualSmallTerminalThree

/-!
# Actual terminal sets selected on an existing mixed C/O free spine

Every selected occurrence is its literal original atom, and its terminal is
the owner in the existing complete-component partition. Empty spectators
remain in that partition. Marking an existing geometric Selection by any
actual whole-three terminal set recovers exactly that set when the original
source is full. Full leaves and two-piece fixed leaves are excluded internally.

This does not construct a Selection for an arbitrary CutTree, identify a
remaining operator, or assert an arbitrary-angular flux/readback identity.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualMixedSelectedTerminalMap

open Classical ActualProfileCutTree ActualMixedSelectedSpine
open ActualCutTreeFinalComponentOrder ActualTerminalAtomPartition ActualTerminalCutClass
open ActualComponentCarrierPartition ComponentRestrictionConstruction
open ActualThreeOriginalAtomReadback ActualCutTreeRegularContact ActualTerminalLocalLaws
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers

noncomputable section

attribute [local instance] Classical.propDecidable

private def freeAtomEmbedding (data : MoleculeData) (wf : data.WellFormed)
    (selection : Finset data.incidence.Atom) :
    (generalCutOutputData data wf selection true).incidence.Atom ↪ data.incidence.Atom where
  toFun atom := (generalCutOutputAtomEquiv data wf selection true atom).val
  inj' _ _ same := (generalCutOutputAtomEquiv data wf selection true).injective
    (Subtype.ext same)

private theorem site_not_mem_freeMap (data : MoleculeData) (wf : data.WellFormed)
    (site : data.incidence.Atom)
    (atoms : Finset (generalCutOutputData data wf (Finset.univ.erase site) true).incidence.Atom) :
    site ∉ atoms.map (freeAtomEmbedding data wf (Finset.univ.erase site)) := by
  intro member
  obtain ⟨atom, _member, same⟩ := Finset.mem_map.mp member
  have included := of_decide_eq_true
    (generalCutOutputAtomEquiv data wf (Finset.univ.erase site) true atom).property
  exact (Finset.mem_erase.mp included).1 same

/-- Original sites are transported only by the actual free-output decoder. -/
def selectedOriginalAtoms {data : MoleculeData} {wf : data.WellFormed}
    {tree : CutTree data wf} (selection : Selection tree) : Finset data.incidence.Atom :=
  match selection with
  | .leaf _ _ => ∅
  | .normalKeep deletion _ _ next =>
      (selectedOriginalAtoms next).map
        (freeAtomEmbedding _ deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom))
  | .normalSelect deletion _ _ next =>
      insert deletion.site.atom ((selectedOriginalAtoms next).map
        (freeAtomEmbedding _ deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom)))
  | .sameSideTwo deletion _ _ _ next =>
      (selectedOriginalAtoms next).map
        (freeAtomEmbedding _ deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom))
  | .mixedTwo deletion _ _ _ _ _ _ _ _ next =>
      (selectedOriginalAtoms next).map
        (freeAtomEmbedding _ deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom))
  | .collisionKeep wf site _ _ _ next =>
      (selectedOriginalAtoms next).map (freeAtomEmbedding _ wf (Finset.univ.erase site))
  | .collisionSelect wf site _ _ _ next =>
      insert site ((selectedOriginalAtoms next).map
        (freeAtomEmbedding _ wf (Finset.univ.erase site)))

theorem selectedOriginalAtoms_card {data : MoleculeData} {wf : data.WellFormed}
    {tree : CutTree data wf} (selection : Selection tree) :
    (selectedOriginalAtoms selection).card = selectedCount selection := by
  induction selection with
  | leaf _ _ => rfl
  | normalKeep deletion shape free next ih =>
      simpa only [selectedOriginalAtoms, selectedCount, Finset.card_map] using ih
  | normalSelect deletion shape free next ih =>
      change (insert deletion.site.atom ((selectedOriginalAtoms next).map
        (freeAtomEmbedding _ deletion.sourceWellFormed
          (Finset.univ.erase deletion.site.atom)))).card = selectedCount next + 1
      rw [Finset.card_insert_of_notMem
        (site_not_mem_freeMap _ deletion.sourceWellFormed deletion.site.atom _),
        Finset.card_map, ih]
  | sameSideTwo deletion shape sameSide free next ih =>
      simpa only [selectedOriginalAtoms, selectedCount, Finset.card_map] using ih
  | mixedTwo deletion shape upper lower upperSide lowerSide upperFixed lowerFixed free next ih =>
      simpa only [selectedOriginalAtoms, selectedCount, Finset.card_map] using ih
  | collisionKeep wf site kind shape free next ih =>
      simpa only [selectedOriginalAtoms, selectedCount, Finset.card_map] using ih
  | collisionSelect wf site kind shape free next ih =>
      change (insert site ((selectedOriginalAtoms next).map
        (freeAtomEmbedding _ wf (Finset.univ.erase site)))).card = selectedCount next + 1
      rw [Finset.card_insert_of_notMem (site_not_mem_freeMap _ wf site _), Finset.card_map, ih]

private theorem leaf_owner_pieceIsThree
    (data : MoleculeData) (wf : data.WellFormed)
    (shape : data.incidence.PieceIsThree Finset.univ Finset.univ)
    (atom : data.incidence.Atom) :
    (terminalData (.leaf data wf) (terminalOfOriginalAtom (.leaf data wf) atom)).incidence.PieceIsThree
      Finset.univ Finset.univ :=
  ActualSmallTerminalThree.component_pieceIsThree data wf shape
    ((atomSigmaEquiv data wf).symm atom).1 ((atomSigmaEquiv data wf).symm atom).2

private theorem selected_head_pieceIsThree
    (data : MoleculeData) (wf : data.WellFormed) (site : data.incidence.Atom)
    (shape : (generalCutOutputData data wf (Finset.univ.erase site) false).incidence.PieceIsThree
      Finset.univ Finset.univ)
    (free : CutTree (generalCutOutputData data wf (Finset.univ.erase site) true)
      (generalCutOutputData_wellFormed data wf (Finset.univ.erase site) true)) :
    let fixed := CutTree.leaf (generalCutOutputData data wf (Finset.univ.erase site) false)
      (generalCutOutputData_wellFormed data wf (Finset.univ.erase site) false)
    (terminalData (.cut (Finset.univ.erase site) free fixed)
      (terminalOfOriginalAtom (.cut (Finset.univ.erase site) free fixed) site)).incidence.PieceIsThree
        Finset.univ Finset.univ := by
  let fixed := CutTree.leaf (generalCutOutputData data wf (Finset.univ.erase site) false)
    (generalCutOutputData_wellFormed data wf (Finset.univ.erase site) false)
  let atom := (generalCutOutputAtomEquiv data wf (Finset.univ.erase site) false).symm
    ⟨site, by simp⟩
  have decoded : (generalCutOutputAtomEquiv data wf (Finset.univ.erase site) false atom).val = site :=
    congrArg Subtype.val ((generalCutOutputAtomEquiv data wf
      (Finset.univ.erase site) false).apply_symm_apply ⟨site, by simp⟩)
  have owner : terminalOfOriginalAtom (.cut (Finset.univ.erase site) free fixed) site =
      Sum.inr (terminalOfOriginalAtom fixed atom) := by
    simpa only [decoded] using terminalOfOriginalAtom_inr (Finset.univ.erase site) free fixed atom
  dsimp only
  rw [owner]
  exact leaf_owner_pieceIsThree _ _ shape atom

private theorem freeMap_owner_pieceIsThree
    (data : MoleculeData) (wf : data.WellFormed) (site : data.incidence.Atom)
    (free : CutTree (generalCutOutputData data wf (Finset.univ.erase site) true)
      (generalCutOutputData_wellFormed data wf (Finset.univ.erase site) true))
    (atoms : Finset (generalCutOutputData data wf (Finset.univ.erase site) true).incidence.Atom)
    (good : ∀ atom ∈ atoms,
      (terminalData free (terminalOfOriginalAtom free atom)).incidence.PieceIsThree
        Finset.univ Finset.univ) :
    let fixed := CutTree.leaf (generalCutOutputData data wf (Finset.univ.erase site) false)
      (generalCutOutputData_wellFormed data wf (Finset.univ.erase site) false)
    ∀ atom ∈ atoms.map (freeAtomEmbedding data wf (Finset.univ.erase site)),
      (terminalData (.cut (Finset.univ.erase site) free fixed)
        (terminalOfOriginalAtom (.cut (Finset.univ.erase site) free fixed) atom)).incidence.PieceIsThree
          Finset.univ Finset.univ := by
  dsimp only
  intro atom member
  obtain ⟨child, selected, same⟩ := Finset.mem_map.mp member
  change (generalCutOutputAtomEquiv data wf (Finset.univ.erase site) true child).val = atom at same
  subst atom
  rw [terminalOfOriginalAtom_inl]
  exact good child selected

/-- The actual owner of every selected C/O site is a whole-three terminal. -/
theorem selectedOriginalAtom_owner {data : MoleculeData} {wf : data.WellFormed}
    {tree : CutTree data wf} (selection : Selection tree) :
    ∀ atom ∈ selectedOriginalAtoms selection,
      (terminalData tree (terminalOfOriginalAtom tree atom)).incidence.PieceIsThree
        Finset.univ Finset.univ := by
  induction selection with
  | leaf _ _ =>
      intro atom member
      exact False.elim (Finset.notMem_empty atom member)
  | normalKeep deletion shape free next ih =>
      exact freeMap_owner_pieceIsThree _ deletion.sourceWellFormed deletion.site.atom free _ ih
  | normalSelect deletion shape free next ih =>
      intro atom member
      rcases Finset.mem_insert.mp member with head | tail
      · subst atom
        exact selected_head_pieceIsThree _ deletion.sourceWellFormed deletion.site.atom shape free
      · exact freeMap_owner_pieceIsThree _ deletion.sourceWellFormed deletion.site.atom free _ ih
          atom tail
  | sameSideTwo deletion shape sameSide free next ih =>
      exact freeMap_owner_pieceIsThree _ deletion.sourceWellFormed deletion.site.atom free _ ih
  | mixedTwo deletion shape upper lower upperSide lowerSide upperFixed lowerFixed free next ih =>
      exact freeMap_owner_pieceIsThree _ deletion.sourceWellFormed deletion.site.atom free _ ih
  | collisionKeep wf site kind shape free next ih =>
      exact freeMap_owner_pieceIsThree _ wf site free _ ih
  | collisionSelect wf site kind shape free next ih =>
      intro atom member
      rcases Finset.mem_insert.mp member with head | tail
      · subst atom
        exact selected_head_pieceIsThree _ wf site shape free
      · exact freeMap_owner_pieceIsThree _ wf site free _ ih atom tail

variable {data : MoleculeData} {wf : data.WellFormed} {tree : CutTree data wf}

/-- An image under the literal owner, with every unselected component retained. -/
def selectedTerminalComponents (selection : Selection tree) : Finset (TerminalComponent tree) :=
  (selectedOriginalAtoms selection).image (terminalOfOriginalAtom tree)

theorem mem_selectedTerminalComponents (selection : Selection tree)
    (terminal : TerminalComponent tree) :
    terminal ∈ selectedTerminalComponents selection ↔
      ∃ atom ∈ selectedOriginalAtoms selection, terminalOfOriginalAtom tree atom = terminal :=
  Finset.mem_image

theorem selectedTerminalComponents_pieceIsThree (selection : Selection tree)
    (terminal : TerminalComponent tree) (member : terminal ∈ selectedTerminalComponents selection) :
    (terminalData tree terminal).incidence.PieceIsThree Finset.univ Finset.univ := by
  obtain ⟨atom, selected, rfl⟩ := (mem_selectedTerminalComponents selection terminal).mp member
  exact selectedOriginalAtom_owner selection atom selected

private theorem decoded_atom_eq_of_same_owner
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

theorem terminalOfOriginalAtom_injOn_selected (selection : Selection tree) :
    Set.InjOn (terminalOfOriginalAtom tree) (selectedOriginalAtoms selection) := by
  intro first firstSelected second _secondSelected same
  exact decoded_atom_eq_of_same_owner (terminalOfOriginalAtom tree first)
    (selectedOriginalAtom_owner selection first firstSelected) first second rfl same.symm

theorem mem_selectedOriginalAtoms_iff_owner (selection : Selection tree)
    (atom : data.incidence.Atom) :
    atom ∈ selectedOriginalAtoms selection ↔
      terminalOfOriginalAtom tree atom ∈ selectedTerminalComponents selection := by
  constructor
  · intro selected
    exact Finset.mem_image.mpr ⟨atom, selected, rfl⟩
  · intro member
    obtain ⟨other, selected, same⟩ := (mem_selectedTerminalComponents selection _).mp member
    have equal : atom = other := decoded_atom_eq_of_same_owner
      (terminalOfOriginalAtom tree other) (selectedOriginalAtom_owner selection other selected)
      atom other same.symm rfl
    exact equal.symm ▸ selected

theorem selectedTerminalComponents_card (selection : Selection tree) :
    (selectedTerminalComponents selection).card = selectedCount selection := by
  rw [selectedTerminalComponents,
    Finset.card_image_of_injOn (terminalOfOriginalAtom_injOn_selected selection),
    selectedOriginalAtoms_card]

def selectedAtomTerminalEquiv (selection : Selection tree) :
    ↥(selectedOriginalAtoms selection) ≃ ↥(selectedTerminalComponents selection) :=
  Equiv.ofBijective
    (fun atom => ⟨terminalOfOriginalAtom tree atom.val,
      Finset.mem_image.mpr ⟨atom.val, atom.property, rfl⟩⟩)
    ⟨by
      intro first second same
      apply Subtype.ext
      exact terminalOfOriginalAtom_injOn_selected selection first.property second.property
        (congrArg Subtype.val same),
     by
      intro terminal
      obtain ⟨atom, selected, owner⟩ :=
        (mem_selectedTerminalComponents selection terminal.val).mp terminal.property
      exact ⟨⟨atom, selected⟩, Subtype.ext owner⟩⟩

theorem selectedAtomTerminalEquiv_apply (selection : Selection tree)
    (atom : ↥(selectedOriginalAtoms selection)) :
    (selectedAtomTerminalEquiv selection atom).val = terminalOfOriginalAtom tree atom.val := rfl

theorem selectedTerminalAtom_decode (selection : Selection tree)
    (terminal : ↥(selectedTerminalComponents selection))
    (atom : (terminalData tree terminal.val).incidence.Atom) :
    terminalAtomSigmaEquiv tree ⟨terminal.val, atom⟩ =
      ((selectedAtomTerminalEquiv selection).symm terminal).val := by
  have owner : terminalOfOriginalAtom tree
      ((selectedAtomTerminalEquiv selection).symm terminal).val = terminal.val :=
    congrArg Subtype.val ((selectedAtomTerminalEquiv selection).apply_symm_apply terminal)
  exact decoded_atom_eq_of_same_owner terminal.val
    (selectedTerminalComponents_pieceIsThree selection terminal.val terminal.property)
    _ _ (terminalOfOriginalAtom_sigma tree terminal.val atom) owner

/-- Preserve the literal C/O kind rather than asserting every selected site is O. -/
theorem selectedTerminalAtom_kind (selection : Selection tree)
    (terminal : ↥(selectedTerminalComponents selection))
    (atom : (terminalData tree terminal.val).incidence.Atom) :
    (terminalData tree terminal.val).incidence.atomKind atom =
      data.incidence.atomKind ((selectedAtomTerminalEquiv selection).symm terminal).val := by
  rw [← terminalAtomSigmaEquiv_kind tree terminal.val atom,
    selectedTerminalAtom_decode selection terminal atom]

private theorem full_component_not_three
    (source : MoleculeData) (wellFormed : source.WellFormed)
    (full : source.IsFull) (component : source.incidence.MoleculeComponent) :
    ¬ (componentRestrictionData source wellFormed {component}).incidence.PieceIsThree
      Finset.univ Finset.univ := by
  intro shape
  let target := (componentRestrictionData source wellFormed {component}).incidence
  let targetWellFormed := canonicalRestrictionWellFormed wellFormed {component}
  let schedule := targetWellFormed.parentAcyclic.definition73AtomLinearization
  obtain ⟨_one, port, _presentations, _atAtom, form, _rest⟩ :=
    ActualSingleFixedComponentPresentation.exists_original_single_fixed_family_and_carriers
      source wellFormed component schedule shape
  exact (target.isFull_iff_no_fixedEnd.mp
    (section15Component_full wellFormed {component} full)) _ form

/-- Only the degree-two transport needed to exclude this actual fixed leaf.
The containing one-atom molecule may have empty spectator components. -/
private theorem two_component_not_three
    (source : MoleculeData) (wellFormed : source.WellFormed)
    (two : source.incidence.PieceIsTwo Finset.univ Finset.univ)
    (component : source.incidence.MoleculeComponent) :
    ¬ (componentRestrictionData source wellFormed {component}).incidence.PieceIsThree
      Finset.univ Finset.univ := by
  intro three
  let T := (componentRestrictionData source wellFormed {component}).incidence
  let r := canonicalComponentRestrictionRealization wellFormed {component}
  obtain ⟨original, allAtoms, degreeTwo⟩ := two
  obtain ⟨atom, targetAtoms, degreeThree⟩ := three
  have onlyOriginal (other : source.incidence.Atom) : other = original := by
    have member := Finset.mem_univ other
    rw [allAtoms] at member
    exact Finset.mem_singleton.mp member
  have onlyTarget (other : T.Atom) : other = atom := by
    have member := Finset.mem_univ other
    rw [targetAtoms] at member
    exact Finset.mem_singleton.mp member
  have form (port : T.Port) :
      T.edgeForm (T.portEdge port) =
        source.incidence.edgeForm (source.incidence.portEdge (r.portEquiv.symm port).val) := by
    have edgeRead := r.portEdge_map (r.portEquiv.symm port)
    have formRead := r.edgeForm_map (r.portEquiv.symm port).edge
    rw [Equiv.apply_symm_apply] at edgeRead
    exact (congrArg T.edgeForm edgeRead).trans formRead
  have member (port : T.Port) :
      port ∈ T.nonFixedPiecePortsIn Finset.univ Finset.univ atom ↔
        (r.portEquiv.symm port).val ∈
          source.incidence.nonFixedPiecePortsIn Finset.univ Finset.univ original := by
    rw [T.mem_nonFixedPiecePortsIn, source.incidence.mem_nonFixedPiecePortsIn,
      T.piecePortForm_of_inside (T.segmentIntact_univ _) (T.segmentIntact_univ _),
      source.incidence.piecePortForm_of_inside
        (source.incidence.segmentIntact_univ _) (source.incidence.segmentIntact_univ _), form]
    exact ⟨fun retained => ⟨onlyOriginal _, retained.2⟩,
      fun retained => ⟨onlyTarget _, retained.2⟩⟩
  have cardinal : (T.nonFixedPiecePortsIn Finset.univ Finset.univ atom).card =
      (source.incidence.nonFixedPiecePortsIn Finset.univ Finset.univ original).card := by
    apply Finset.card_bij (fun port _ => (r.portEquiv.symm port).val)
    · intro port retained
      exact (member port).mp retained
    · intro first _firstMember second _secondMember same
      exact r.portEquiv.symm.injective (Subtype.ext same)
    · intro port retained
      let originalPort := portAtRetainedAtom {component} (r.atomEquiv.symm atom) port
        ((onlyOriginal _).trans (onlyOriginal _).symm)
      have decoded : (r.portEquiv.symm (r.portEquiv originalPort)).val = port :=
        congrArg Subtype.val (r.portEquiv.symm_apply_apply originalPort)
      refine ⟨r.portEquiv originalPort, ?_, decoded⟩
      apply (member _).mpr
      rw [decoded]
      exact retained
  have sameDegree : T.pieceDegree Finset.univ Finset.univ atom =
      source.incidence.pieceDegree Finset.univ Finset.univ original := cardinal
  have impossible : (3 : ℕ) = 2 := degreeThree.symm.trans (sameDegree.trans degreeTwo.1)
  omega

private def freeSelected {A B : Type*} [Fintype A]
    (selected : Finset (A ⊕ B)) : Finset A :=
  Finset.univ.filter (fun terminal => Sum.inl terminal ∈ selected)

private theorem mem_freeSelected {A B : Type*} [Fintype A]
    (selected : Finset (A ⊕ B)) (terminal : A) :
    terminal ∈ freeSelected selected ↔ Sum.inl terminal ∈ selected := by
  simp only [freeSelected, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Change only selected/kept marks on the supplied actual geometric spine. -/
def markSelected {source : MoleculeData} {wellFormed : source.WellFormed}
    {actualTree : CutTree source wellFormed} (skeleton : Selection actualTree) :
    Finset (TerminalComponent actualTree) → Selection actualTree :=
  match skeleton with
  | .leaf source wellFormed => fun _ => .leaf source wellFormed
  | .normalKeep deletion shape free next => fun selected =>
      if terminalOfOriginalAtom _ deletion.site.atom ∈ selected then
        .normalSelect deletion shape free (markSelected next (freeSelected selected))
      else .normalKeep deletion shape free (markSelected next (freeSelected selected))
  | .normalSelect deletion shape free next => fun selected =>
      if terminalOfOriginalAtom _ deletion.site.atom ∈ selected then
        .normalSelect deletion shape free (markSelected next (freeSelected selected))
      else .normalKeep deletion shape free (markSelected next (freeSelected selected))
  | .sameSideTwo deletion shape sameSide free next => fun selected =>
      .sameSideTwo deletion shape sameSide free (markSelected next (freeSelected selected))
  | .mixedTwo deletion shape upper lower upperSide lowerSide upperFixed lowerFixed free next =>
      fun selected => .mixedTwo deletion shape upper lower upperSide lowerSide upperFixed lowerFixed
        free (markSelected next (freeSelected selected))
  | .collisionKeep wellFormed site kind shape free next => fun selected =>
      if terminalOfOriginalAtom _ site ∈ selected then
        .collisionSelect wellFormed site kind shape free (markSelected next (freeSelected selected))
      else .collisionKeep wellFormed site kind shape free (markSelected next (freeSelected selected))
  | .collisionSelect wellFormed site kind shape free next => fun selected =>
      if terminalOfOriginalAtom _ site ∈ selected then
        .collisionSelect wellFormed site kind shape free (markSelected next (freeSelected selected))
      else .collisionKeep wellFormed site kind shape free (markSelected next (freeSelected selected))

private theorem mark_head_atoms_iff
    (source : MoleculeData) (wellFormed : source.WellFormed) (site : source.incidence.Atom)
    (free : CutTree (generalCutOutputData source wellFormed (Finset.univ.erase site) true)
      (generalCutOutputData_wellFormed source wellFormed (Finset.univ.erase site) true))
    (fixed : CutTree (generalCutOutputData source wellFormed (Finset.univ.erase site) false)
      (generalCutOutputData_wellFormed source wellFormed (Finset.univ.erase site) false))
    (selected : Finset (TerminalComponent free ⊕ TerminalComponent fixed))
    (atoms : Finset (generalCutOutputData source wellFormed (Finset.univ.erase site) true).incidence.Atom)
    (tail : ∀ atom, atom ∈ atoms ↔ terminalOfOriginalAtom free atom ∈
      @freeSelected (TerminalComponent free) (TerminalComponent fixed) _ selected)
    (atom : source.incidence.Atom) :
    atom ∈ (if (show TerminalComponent free ⊕ TerminalComponent fixed from
      by simpa only [TerminalComponent] using
        (terminalOfOriginalAtom (CutTree.cut (data := source)
          (wellFormed := wellFormed) (Finset.univ.erase site) free fixed) site)) ∈ selected
      then insert site (atoms.map (freeAtomEmbedding source wellFormed (Finset.univ.erase site)))
      else atoms.map (freeAtomEmbedding source wellFormed (Finset.univ.erase site))) ↔
      (show TerminalComponent free ⊕ TerminalComponent fixed from
        by simpa only [TerminalComponent] using
          (terminalOfOriginalAtom (CutTree.cut (data := source)
            (wellFormed := wellFormed) (Finset.univ.erase site) free fixed) atom)) ∈ selected := by
  by_cases equal : atom = site
  · subst atom
    by_cases marked : (show TerminalComponent free ⊕ TerminalComponent fixed from
      terminalOfOriginalAtom (CutTree.cut (data := source)
        (wellFormed := wellFormed) (Finset.univ.erase site) free fixed) site) ∈ selected
    · rw [ite_eq_left marked]
      exact iff_of_true (Finset.mem_insert_self _ _) marked
    · rw [ite_eq_right marked]
      exact iff_of_false (site_not_mem_freeMap source wellFormed site atoms) marked
  · let child := (generalCutOutputAtomEquiv source wellFormed
      (Finset.univ.erase site) true).symm ⟨atom, by simpa using equal⟩
    have decoded : freeAtomEmbedding source wellFormed (Finset.univ.erase site) child = atom :=
      congrArg Subtype.val ((generalCutOutputAtomEquiv source wellFormed
        (Finset.univ.erase site) true).apply_symm_apply ⟨atom, by simpa using equal⟩)
    have mapped : atom ∈ atoms.map (freeAtomEmbedding source wellFormed (Finset.univ.erase site)) ↔
        child ∈ atoms := by
      constructor
      · intro member
        obtain ⟨other, included, same⟩ := Finset.mem_map.mp member
        have sameChild : other = child :=
          (freeAtomEmbedding source wellFormed (Finset.univ.erase site)).injective
            (same.trans decoded.symm)
        exact sameChild ▸ included
      · intro included
        exact Finset.mem_map.mpr ⟨child, included, decoded⟩
    have owner : terminalOfOriginalAtom (CutTree.cut (data := source)
        (wellFormed := wellFormed) (Finset.univ.erase site) free fixed) atom =
        Sum.inl (terminalOfOriginalAtom free child) := by
      have readback := terminalOfOriginalAtom_inl (Finset.univ.erase site) free fixed child
      change terminalOfOriginalAtom (CutTree.cut (data := source)
        (wellFormed := wellFormed) (Finset.univ.erase site) free fixed)
        (freeAtomEmbedding source wellFormed (Finset.univ.erase site) child) = _ at readback
      rw [decoded] at readback
      exact readback
    have tailIff : atom ∈ atoms.map (freeAtomEmbedding source wellFormed (Finset.univ.erase site)) ↔
        (show TerminalComponent free ⊕ TerminalComponent fixed from
          terminalOfOriginalAtom (CutTree.cut (data := source)
            (wellFormed := wellFormed) (Finset.univ.erase site) free fixed) atom) ∈ selected := by
      rw [mapped, tail, mem_freeSelected, owner]
    by_cases marked : (show TerminalComponent free ⊕ TerminalComponent fixed from
      terminalOfOriginalAtom (CutTree.cut (data := source)
        (wellFormed := wellFormed) (Finset.univ.erase site) free fixed) site) ∈ selected
    · simpa only [ite_eq_left marked, Finset.mem_insert, equal, false_or] using tailIff
    · simpa only [ite_eq_right marked] using tailIff

private theorem two_head_not_selected
    (source : MoleculeData) (wellFormed : source.WellFormed) (site : source.incidence.Atom)
    (shape : (generalCutOutputData source wellFormed (Finset.univ.erase site) false).incidence.PieceIsTwo
      Finset.univ Finset.univ)
    (free : CutTree (generalCutOutputData source wellFormed (Finset.univ.erase site) true)
      (generalCutOutputData_wellFormed source wellFormed (Finset.univ.erase site) true)) :
    let fixed := CutTree.leaf (generalCutOutputData source wellFormed (Finset.univ.erase site) false)
      (generalCutOutputData_wellFormed source wellFormed (Finset.univ.erase site) false)
    ∀ (selected : Finset (TerminalComponent (.cut (Finset.univ.erase site) free fixed))),
      (∀ terminal ∈ selected,
        (terminalData (.cut (Finset.univ.erase site) free fixed) terminal).incidence.PieceIsThree
          Finset.univ Finset.univ) →
      terminalOfOriginalAtom (.cut (Finset.univ.erase site) free fixed) site ∉ selected := by
  dsimp only
  let fixed := CutTree.leaf (generalCutOutputData source wellFormed (Finset.univ.erase site) false)
    (generalCutOutputData_wellFormed source wellFormed (Finset.univ.erase site) false)
  intro selected three member
  let atom := (generalCutOutputAtomEquiv source wellFormed (Finset.univ.erase site) false).symm
    ⟨site, by simp⟩
  have decoded :
      (generalCutOutputAtomEquiv source wellFormed (Finset.univ.erase site) false atom).val = site :=
    congrArg Subtype.val ((generalCutOutputAtomEquiv source wellFormed
      (Finset.univ.erase site) false).apply_symm_apply ⟨site, by simp⟩)
  have owner : terminalOfOriginalAtom (.cut (Finset.univ.erase site) free fixed) site =
      Sum.inr (terminalOfOriginalAtom fixed atom) := by
    simpa only [decoded] using terminalOfOriginalAtom_inr (Finset.univ.erase site) free fixed atom
  have selectedThree := three _ member
  rw [owner] at selectedThree
  exact two_component_not_three _ _ shape (terminalOfOriginalAtom fixed atom) selectedThree

/-- Exact original-atom membership, including every originally unselected site. -/
theorem mem_selectedOriginalAtoms_markSelected
    (skeleton : Selection tree) :
    ∀ (_full : data.IsFull) (selected : Finset (TerminalComponent tree)),
      (∀ terminal ∈ selected,
        (terminalData tree terminal).incidence.PieceIsThree Finset.univ Finset.univ) →
      ∀ atom, atom ∈ selectedOriginalAtoms (markSelected skeleton selected) ↔
        terminalOfOriginalAtom tree atom ∈ selected := by
  induction skeleton with
  | leaf source wellFormed =>
      intro full selected three atom
      have notSelected : terminalOfOriginalAtom (.leaf source wellFormed) atom ∉ selected := by
        intro member
        exact full_component_not_three source wellFormed full _ (three _ member)
      simp only [markSelected, selectedOriginalAtoms, Finset.notMem_empty, notSelected]
  | normalKeep deletion shape free next ih =>
      intro full selected three
      have tail := ih (ActualGeneralFreeFullness.generalCutOutput_free_isFull _
        deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom) full)
        (freeSelected selected) (fun terminal member =>
          three (Sum.inl terminal) ((mem_freeSelected selected terminal).mp member))
      intro atom
      have step := mark_head_atoms_iff _ deletion.sourceWellFormed deletion.site.atom free _
        selected (selectedOriginalAtoms (markSelected next (freeSelected selected))) tail atom
      split_ifs at step with marked
      · have marked' : terminalOfOriginalAtom _ deletion.site.atom ∈ selected := marked
        simp only [markSelected, ite_eq_left marked', selectedOriginalAtoms]
        convert step using 1
        rfl
      · have marked' : terminalOfOriginalAtom _ deletion.site.atom ∉ selected := marked
        simp only [markSelected, ite_eq_right marked', selectedOriginalAtoms]
        convert step using 1
        rfl
  | normalSelect deletion shape free next ih =>
      intro full selected three
      have tail := ih (ActualGeneralFreeFullness.generalCutOutput_free_isFull _
        deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom) full)
        (freeSelected selected) (fun terminal member =>
          three (Sum.inl terminal) ((mem_freeSelected selected terminal).mp member))
      intro atom
      have step := mark_head_atoms_iff _ deletion.sourceWellFormed deletion.site.atom free _
        selected (selectedOriginalAtoms (markSelected next (freeSelected selected))) tail atom
      split_ifs at step with marked
      · have marked' : terminalOfOriginalAtom _ deletion.site.atom ∈ selected := marked
        simp only [markSelected, ite_eq_left marked', selectedOriginalAtoms]
        convert step using 1
        rfl
      · have marked' : terminalOfOriginalAtom _ deletion.site.atom ∉ selected := marked
        simp only [markSelected, ite_eq_right marked', selectedOriginalAtoms]
        convert step using 1
        rfl
  | sameSideTwo deletion shape sameSide free next ih =>
      intro full selected three
      have tail := ih (ActualGeneralFreeFullness.generalCutOutput_free_isFull _
        deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom) full)
        (freeSelected selected) (fun terminal member =>
          three (Sum.inl terminal) ((mem_freeSelected selected terminal).mp member))
      have notSelected := two_head_not_selected _ deletion.sourceWellFormed deletion.site.atom
        shape free selected three
      intro atom
      have step := mark_head_atoms_iff _ deletion.sourceWellFormed deletion.site.atom free _
        selected (selectedOriginalAtoms (markSelected next (freeSelected selected))) tail atom
      split_ifs at step with marked
      · exact (notSelected marked).elim
      · dsimp only [markSelected, selectedOriginalAtoms]
        convert step using 1
        rfl
  | mixedTwo deletion shape upper lower upperSide lowerSide upperFixed lowerFixed free next ih =>
      intro full selected three
      have tail := ih (ActualGeneralFreeFullness.generalCutOutput_free_isFull _
        deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom) full)
        (freeSelected selected) (fun terminal member =>
          three (Sum.inl terminal) ((mem_freeSelected selected terminal).mp member))
      have notSelected := two_head_not_selected _ deletion.sourceWellFormed deletion.site.atom
        shape free selected three
      intro atom
      have step := mark_head_atoms_iff _ deletion.sourceWellFormed deletion.site.atom free _
        selected (selectedOriginalAtoms (markSelected next (freeSelected selected))) tail atom
      split_ifs at step with marked
      · exact (notSelected marked).elim
      · dsimp only [markSelected, selectedOriginalAtoms]
        convert step using 1
        rfl
  | collisionKeep wellFormed site kind shape free next ih =>
      intro full selected three
      have tail := ih (ActualGeneralFreeFullness.generalCutOutput_free_isFull _ wellFormed
        (Finset.univ.erase site) full) (freeSelected selected) (fun terminal member =>
          three (Sum.inl terminal) ((mem_freeSelected selected terminal).mp member))
      intro atom
      have step := mark_head_atoms_iff _ wellFormed site free _ selected
        (selectedOriginalAtoms (markSelected next (freeSelected selected))) tail atom
      split_ifs at step with marked
      · have marked' : terminalOfOriginalAtom _ site ∈ selected := marked
        simp only [markSelected, ite_eq_left marked', selectedOriginalAtoms]
        convert step using 1
        rfl
      · have marked' : terminalOfOriginalAtom _ site ∉ selected := marked
        simp only [markSelected, ite_eq_right marked', selectedOriginalAtoms]
        convert step using 1
        rfl
  | collisionSelect wellFormed site kind shape free next ih =>
      intro full selected three
      have tail := ih (ActualGeneralFreeFullness.generalCutOutput_free_isFull _ wellFormed
        (Finset.univ.erase site) full) (freeSelected selected) (fun terminal member =>
          three (Sum.inl terminal) ((mem_freeSelected selected terminal).mp member))
      intro atom
      have step := mark_head_atoms_iff _ wellFormed site free _ selected
        (selectedOriginalAtoms (markSelected next (freeSelected selected))) tail atom
      split_ifs at step with marked
      · have marked' : terminalOfOriginalAtom _ site ∈ selected := marked
        simp only [markSelected, ite_eq_left marked', selectedOriginalAtoms]
        convert step using 1
        rfl
      · have marked' : terminalOfOriginalAtom _ site ∉ selected := marked
        simp only [markSelected, ite_eq_right marked', selectedOriginalAtoms]
        convert step using 1
        rfl

/-- Every supplied actual whole-three terminal is marked, and no other one is.
Fullness is used only to exclude a selected terminal in the terminal FREE leaf. -/
theorem selectedTerminalComponents_markSelected
    (skeleton : Selection tree) (full : data.IsFull)
    (selected : Finset (TerminalComponent tree))
    (three : ∀ terminal ∈ selected,
      (terminalData tree terminal).incidence.PieceIsThree Finset.univ Finset.univ) :
    selectedTerminalComponents (markSelected skeleton selected) = selected := by
  ext terminal
  constructor
  · intro member
    obtain ⟨atom, chosen, owner⟩ :=
      (mem_selectedTerminalComponents (markSelected skeleton selected) terminal).mp member
    exact owner ▸ (mem_selectedOriginalAtoms_markSelected skeleton full selected three atom).mp chosen
  · intro member
    obtain ⟨atom, _allAtoms, _degree⟩ := three terminal member
    let original := terminalAtomSigmaEquiv tree ⟨terminal, atom⟩
    have owner : terminalOfOriginalAtom tree original = terminal :=
      terminalOfOriginalAtom_sigma tree terminal atom
    apply (mem_selectedTerminalComponents (markSelected skeleton selected) terminal).mpr
    refine ⟨original, ?_, owner⟩
    exact (mem_selectedOriginalAtoms_markSelected skeleton full selected three original).mpr
      (owner.symm ▸ member)

theorem selectedCount_markSelected
    (skeleton : Selection tree) (full : data.IsFull)
    (selected : Finset (TerminalComponent tree))
    (three : ∀ terminal ∈ selected,
      (terminalData tree terminal).incidence.PieceIsThree Finset.univ Finset.univ) :
    selectedCount (markSelected skeleton selected) = selected.card := by
  rw [← selectedTerminalComponents_card, selectedTerminalComponents_markSelected skeleton full selected three]

end

end Boltzmann.Molecule.ActualMixedSelectedTerminalMap
