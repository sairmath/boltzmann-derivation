module

public import Boltzmann.Molecule.ActualSelectedSpineOriginalFlux
public import Boltzmann.Molecule.ActualTerminalCutClass
public import Boltzmann.Molecule.ActualThreeOriginalAtomReadback

/-!
# Literal selected terminal components of the actual O free spine

Selected original atoms are sent through the EXISTING terminal atom
partition. At a selected head, only the complete component containing the
actual fixed-child atom is selected; spectator empty components remain in
the original terminal carrier. Canonical restriction preserves all ports
at that atom and hence its degree three, without a connectivity premise.

This supplies the actual selected terminal finset, its cardinal and exact
atom decoder for the simultaneous velocity-image consumer. It is geometry
on the existing O Mask, not arbitrary C-tree coverage or a source identity.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualSelectedSpineTerminalMap

open Classical
open ActualProfileCutTree ActualNativeFreeSpine ActualSelectedFreeSpineAngular
open ActualSelectedSpineOriginalFlux ActualCutTreeFinalComponentOrder
open ActualTerminalAtomPartition ActualTerminalCutClass ActualComponentCarrierPartition
open ComponentRestrictionConstruction ActualThreeOriginalAtomReadback
open ActualCutTreeRegularContact ActualTerminalLocalLaws
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers MoleculeData.GeneralCutOutputFactors

noncomputable section

attribute [local instance] Classical.propDecidable

/-- A nonempty singleton-component restriction of a whole one-atom
degree-three molecule preserves the actual degree. Empty spectator edges
need not belong to this component and are not assumed absent. -/
private theorem component_pieceIsThree
    (data : MoleculeData) (wf : data.WellFormed)
    (shape : data.incidence.PieceIsThree Finset.univ Finset.univ)
    (component : data.incidence.MoleculeComponent)
    (atom : (componentRestrictionData data wf {component}).incidence.Atom) :
    (componentRestrictionData data wf {component}).incidence.PieceIsThree
      Finset.univ Finset.univ := by
  let T := (componentRestrictionData data wf {component}).incidence
  let r := canonicalComponentRestrictionRealization wf {component}
  obtain ⟨original, allAtoms, degree⟩ := shape
  have onlyOriginal (other : data.incidence.Atom) : other = original := by
    have member := Finset.mem_univ other
    rw [allAtoms] at member
    exact Finset.mem_singleton.mp member
  have onlyTarget (other : T.Atom) : other = atom := by
    apply r.atomEquiv.symm.injective
    apply Subtype.ext
    exact (onlyOriginal _).trans (onlyOriginal _).symm
  have form (port : T.Port) :
      T.edgeForm (T.portEdge port) =
        data.incidence.edgeForm (data.incidence.portEdge (r.portEquiv.symm port).val) := by
    have edgeRead := r.portEdge_map (r.portEquiv.symm port)
    have formRead := r.edgeForm_map (r.portEquiv.symm port).edge
    rw [Equiv.apply_symm_apply] at edgeRead
    exact (congrArg T.edgeForm edgeRead).trans formRead
  have member (port : T.Port) :
      port ∈ T.nonFixedPiecePortsIn Finset.univ Finset.univ atom ↔
        (r.portEquiv.symm port).val ∈
          data.incidence.nonFixedPiecePortsIn Finset.univ Finset.univ original := by
    rw [T.mem_nonFixedPiecePortsIn, data.incidence.mem_nonFixedPiecePortsIn,
      T.piecePortForm_of_inside (T.segmentIntact_univ _) (T.segmentIntact_univ _),
      data.incidence.piecePortForm_of_inside
        (data.incidence.segmentIntact_univ _) (data.incidence.segmentIntact_univ _), form]
    constructor
    · intro retained
      exact ⟨onlyOriginal _, retained.2⟩
    · intro retained
      exact ⟨onlyTarget _, retained.2⟩
  have cardinal : (T.nonFixedPiecePortsIn Finset.univ Finset.univ atom).card =
      (data.incidence.nonFixedPiecePortsIn Finset.univ Finset.univ original).card := by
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
  refine ⟨atom, ?_, cardinal.trans degree⟩
  ext other
  simp only [Finset.mem_univ, Finset.mem_singleton]
  exact ⟨fun _ => onlyTarget other, fun _ => trivial⟩

private theorem leaf_owner_pieceIsThree
    (data : MoleculeData) (wf : data.WellFormed)
    (shape : data.incidence.PieceIsThree Finset.univ Finset.univ)
    (atom : data.incidence.Atom) :
    (terminalData (.leaf data wf) (terminalOfOriginalAtom (.leaf data wf) atom)).incidence.PieceIsThree
      Finset.univ Finset.univ :=
  component_pieceIsThree data wf shape ((atomSigmaEquiv data wf).symm atom).1
    ((atomSigmaEquiv data wf).symm atom).2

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
    simpa only [decoded] using
      terminalOfOriginalAtom_inr (Finset.univ.erase site) free fixed atom
  dsimp only
  rw [owner]
  exact leaf_owner_pieceIsThree _ _ shape atom

variable {data : MoleculeData} {wf : data.WellFormed} {tree : CutTree data wf}
  {spine : FreeSpine tree}

/-- Every selected original atom is owned by its literal normal-three
terminal, and its kind is the original O kind. The proof follows the exact
free decoder at each kept or selected node, without deleting other terminals. -/
theorem selectedOriginalAtom_owner (mask : Mask spine) :
    ∀ atom ∈ selectedOriginalAtoms mask,
      (terminalData tree (terminalOfOriginalAtom tree atom)).incidence.PieceIsThree
        Finset.univ Finset.univ ∧ data.incidence.atomKind atom = .O := by
  induction mask with
  | leaf _ _ =>
      intro atom member
      exact False.elim (Finset.notMem_empty atom member)
  | normalKeep deletion shape free rest next ih =>
      intro atom member
      obtain ⟨child, selected, same⟩ := Finset.mem_map.mp member
      change (generalCutOutputAtomEquiv _ deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) true child).val = atom at same
      subst atom
      rw [terminalOfOriginalAtom_inl]
      exact ⟨(ih child selected).1,
        (generalCutOutput_atomKind _ deletion.sourceWellFormed
          (Finset.univ.erase deletion.site.atom) true child).symm.trans (ih child selected).2⟩
  | normalSelect deletion shape free rest next ih =>
      intro atom member
      rcases Finset.mem_insert.mp member with head | tail
      · subst atom
        exact ⟨selected_head_pieceIsThree _ deletion.sourceWellFormed
          deletion.site.atom shape free, deletion.site.isO⟩
      · obtain ⟨child, selected, same⟩ := Finset.mem_map.mp tail
        change (generalCutOutputAtomEquiv _ deletion.sourceWellFormed
          (Finset.univ.erase deletion.site.atom) true child).val = atom at same
        subst atom
        rw [terminalOfOriginalAtom_inl]
        exact ⟨(ih child selected).1,
          (generalCutOutput_atomKind _ deletion.sourceWellFormed
            (Finset.univ.erase deletion.site.atom) true child).symm.trans (ih child selected).2⟩
  | sameSideTwo deletion shape sameSide free rest next ih =>
      intro atom member
      obtain ⟨child, selected, same⟩ := Finset.mem_map.mp member
      change (generalCutOutputAtomEquiv _ deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) true child).val = atom at same
      subst atom
      rw [terminalOfOriginalAtom_inl]
      exact ⟨(ih child selected).1,
        (generalCutOutput_atomKind _ deletion.sourceWellFormed
          (Finset.univ.erase deletion.site.atom) true child).symm.trans (ih child selected).2⟩
  | mixedTwo deletion shape upper lower upperSide lowerSide upperFixed lowerFixed
      free rest next ih =>
      intro atom member
      obtain ⟨child, selected, same⟩ := Finset.mem_map.mp member
      change (generalCutOutputAtomEquiv _ deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) true child).val = atom at same
      subst atom
      rw [terminalOfOriginalAtom_inl]
      exact ⟨(ih child selected).1,
        (generalCutOutput_atomKind _ deletion.sourceWellFormed
          (Finset.univ.erase deletion.site.atom) true child).symm.trans (ih child selected).2⟩

/-- Selection is the image under actual ownership, not a cardinality-
chosen list. All unselected and empty components remain in TerminalComponent. -/
def selectedTerminalComponents (mask : Mask spine) : Finset (TerminalComponent tree) :=
  (selectedOriginalAtoms mask).image (terminalOfOriginalAtom tree)

theorem mem_selectedTerminalComponents (mask : Mask spine)
    (terminal : TerminalComponent tree) :
    terminal ∈ selectedTerminalComponents mask ↔
      ∃ atom ∈ selectedOriginalAtoms mask, terminalOfOriginalAtom tree atom = terminal :=
  Finset.mem_image

/-- Exactly the actual normal-terminal geometry accepted by the existing
simultaneous selected velocity-image theorem. -/
theorem selectedTerminalComponents_pieceIsThree (mask : Mask spine)
    (terminal : TerminalComponent tree) (member : terminal ∈ selectedTerminalComponents mask) :
    (terminalData tree terminal).incidence.PieceIsThree Finset.univ Finset.univ := by
  obtain ⟨atom, selected, rfl⟩ := (mem_selectedTerminalComponents mask terminal).mp member
  exact (selectedOriginalAtom_owner mask atom selected).1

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

/-- No two selected original sites share a selected terminal. This is
derived from actual one-atom terminal geometry, not imposed on the Mask. -/
theorem terminalOfOriginalAtom_injOn_selected (mask : Mask spine) :
    Set.InjOn (terminalOfOriginalAtom tree) (selectedOriginalAtoms mask) := by
  intro first firstSelected second _secondSelected same
  exact decoded_atom_eq_of_same_owner (terminalOfOriginalAtom tree first)
    (selectedOriginalAtom_owner mask first firstSelected).1 first second rfl same.symm

/-- Selection contains precisely all original atoms of the selected
terminal components, not merely one arbitrarily chosen representative. -/
theorem mem_selectedOriginalAtoms_iff_owner (mask : Mask spine)
    (atom : data.incidence.Atom) :
    atom ∈ selectedOriginalAtoms mask ↔
      terminalOfOriginalAtom tree atom ∈ selectedTerminalComponents mask := by
  constructor
  · intro selected
    exact Finset.mem_image.mpr ⟨atom, selected, rfl⟩
  · intro member
    obtain ⟨other, selected, same⟩ :=
      (mem_selectedTerminalComponents mask _).mp member
    have equal : atom = other := decoded_atom_eq_of_same_owner
      (terminalOfOriginalAtom tree other) (selectedOriginalAtom_owner mask other selected).1
      atom other same.symm rfl
    exact equal.symm ▸ selected

theorem selectedTerminalComponents_card (mask : Mask spine) :
    (selectedTerminalComponents mask).card = selectedCount mask := by
  rw [selectedTerminalComponents,
    Finset.card_image_of_injOn (terminalOfOriginalAtom_injOn_selected mask),
    selectedOriginalAtoms_card]

/-- The actual owner map is a bijection from selected ORIGINAL atoms to
selected terminal components. This does not choose names by cardinality. -/
def selectedAtomTerminalEquiv (mask : Mask spine) :
    ↥(selectedOriginalAtoms mask) ≃ ↥(selectedTerminalComponents mask) :=
  Equiv.ofBijective
    (fun atom => ⟨terminalOfOriginalAtom tree atom.val,
      Finset.mem_image.mpr ⟨atom.val, atom.property, rfl⟩⟩)
    ⟨by
      intro first second same
      apply Subtype.ext
      exact terminalOfOriginalAtom_injOn_selected mask first.property second.property
        (congrArg Subtype.val same),
     by
      intro terminal
      obtain ⟨atom, selected, owner⟩ :=
        (mem_selectedTerminalComponents mask terminal.val).mp terminal.property
      exact ⟨⟨atom, selected⟩, Subtype.ext owner⟩⟩

theorem selectedAtomTerminalEquiv_apply (mask : Mask spine)
    (atom : ↥(selectedOriginalAtoms mask)) :
    (selectedAtomTerminalEquiv mask atom).val = terminalOfOriginalAtom tree atom.val := rfl

/-- Every local atom of the selected terminal decodes to the SAME selected
original site supplied by the inverse literal owner bijection. -/
theorem selectedTerminalAtom_decode (mask : Mask spine)
    (terminal : ↥(selectedTerminalComponents mask))
    (atom : (terminalData tree terminal.val).incidence.Atom) :
    terminalAtomSigmaEquiv tree ⟨terminal.val, atom⟩ =
      ((selectedAtomTerminalEquiv mask).symm terminal).val := by
  have owner : terminalOfOriginalAtom tree
      ((selectedAtomTerminalEquiv mask).symm terminal).val = terminal.val :=
    congrArg Subtype.val ((selectedAtomTerminalEquiv mask).apply_symm_apply terminal)
  exact decoded_atom_eq_of_same_owner terminal.val
    (selectedTerminalComponents_pieceIsThree mask terminal.val terminal.property)
    _ _ (terminalOfOriginalAtom_sigma tree terminal.val atom) owner

theorem selectedTerminalAtom_isO (mask : Mask spine)
    (terminal : ↥(selectedTerminalComponents mask))
    (atom : (terminalData tree terminal.val).incidence.Atom) :
    (terminalData tree terminal.val).incidence.atomKind atom = .O := by
  rw [← terminalAtomSigmaEquiv_kind tree terminal.val atom,
    selectedTerminalAtom_decode mask terminal atom]
  exact (selectedOriginalAtom_owner mask _
    ((selectedAtomTerminalEquiv mask).symm terminal).property).2

/-- The selected terminal's literal ordered incoming/outgoing pairs and
signed clock read the same selected original atom on genuine original
regular contact. No new source, angular-parameter or fixed-fiber premise
is substituted for the existing actual terminal readback theorem. -/
theorem selectedTerminal_readback_of_regular (mask : Mask spine) (d : ℕ)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (originalFixed : Definition73FixedPhaseConfiguration d data.incidence)
    (input : Definition73RealAssociatedVariables d data.incidence)
    (regular : ∀ original : data.incidence.Atom,
      (definition73GlueFixedPhase d data.incidence originalFixed input.1, input.2) ∈
        (presentations original).definition73RegularContactStateSet epsilon)
    (terminal : ↥(selectedTerminalComponents mask))
    (atom : (terminalData tree terminal.val).incidence.Atom) :
    let original := ((selectedAtomTerminalEquiv mask).symm terminal).val
    let state := terminalState tree d originalFixed input terminal.val
    let p := terminalPresentations tree presentations terminal.val atom
    state.2 atom = input.2 original ∧
      p.incomingPhasePair state.1 = (presentations original).incomingPhasePair
        (definition73GlueFixedPhase d data.incidence originalFixed input.1) ∧
      p.outgoingPhasePair state.1 = (presentations original).outgoingPhasePair
        (definition73GlueFixedPhase d data.incidence originalFixed input.1) := by
  have readback := (terminal_atom_readback_of_regular tree d presentations epsilon
    originalFixed input regular terminal.val atom).2
  have decoded := selectedTerminalAtom_decode mask terminal atom
  exact ⟨readback.1.trans (congrArg input.2 decoded),
    readback.2.1.trans (congrArg (fun original =>
      (presentations original).incomingPhasePair
        (definition73GlueFixedPhase d data.incidence originalFixed input.1)) decoded),
    readback.2.2.trans (congrArg (fun original =>
      (presentations original).outgoingPhasePair
        (definition73GlueFixedPhase d data.incidence originalFixed input.1)) decoded)⟩

end

end Boltzmann.Molecule.ActualSelectedSpineTerminalMap
