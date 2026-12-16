module

public import Boltzmann.Molecule.ActualThreeNativePairing

/-!
# Actual whole-{3} nonowner copies have a native one-fixed O presentation

The literal whole-{3} predicate supplies one atom and one fixed carrier.
The actual nonowner copy supplies its own CreatedEvent fixed end and O
simple pair, so the sole atom is O and the sole fixed end is precisely
nativeFixed, not a new boundary choice. The same serial pair identifies
nativeStar with slot0 on the opposite side of the anchored presentation.

Both complete end carriers come from the existing canonical singleton
component theorems, transported through the actual tree. The comparison
with any supplied native presentation is its already-proved direct-or-
simultaneous-swap relation; an original second slot is not silently
treated as a first slot. No bottom-side, slot0, regularity, source-law,
or contact-measure assumption is introduced.

This is only the finite presentation input to the retained bottom/top O
kernel consumer. It asserts neither source symmetry nor a measure law.
Ignored draft, uncompiled; ROOT alone compiles and promotes it.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualOneFixedOPresentation

open Classical ActualProfileCutTree ActualCutTreeFinalComponentOrder
open ActualNonownerNativeCopyFactor
open RawIncidence.Definition73AtomBranchPresentation

noncomputable section

private theorem terminal_singleton_end_shapes
    {data : MoleculeData} {wf : data.WellFormed} (tree : CutTree data wf) :
    ∀ (terminal : TerminalComponent tree)
      (_one : (terminalData tree terminal).incidence.atomCount = 1)
      (atom : (terminalData tree terminal).incidence.Atom)
      (p : (terminalData tree terminal).incidence.Definition73AtomBranchPresentation atom),
      (∀ edge : (terminalData tree terminal).incidence.Edge,
        (terminalData tree terminal).incidence.IsBottomEnd edge ↔
          edge = p.bottomEdgeAtSlot 0 ∨ edge = p.bottomEdgeAtSlot 1) ∧
      (∀ edge : (terminalData tree terminal).incidence.Edge,
        (terminalData tree terminal).incidence.IsTopEnd edge ↔
          edge = p.topEdgeAtSlot 0 ∨ edge = p.topEdgeAtSlot 1) := by
  induction tree with
  | leaf source wellFormed =>
      intro component one atom p
      exact ⟨ActualSingleAtomComponentBottomShape.canonical_singleton_bottom_shape
        source wellFormed component one atom p,
        ActualSingleAtomComponentTopShape.canonical_singleton_top_shape
          source wellFormed component one atom p⟩
  | @cut data wellFormed selection free fixed ihFree ihFixed =>
      intro terminal
      cases terminal with
      | inl terminal => exact ihFree terminal
      | inr terminal => exact ihFixed terminal

/-- The actual copy identifies the unique fixed end, the sole O atom,
its exact opposite-side free mate, and both full native end carriers.
The adapted family is compared to the supplied family by the genuine
simultaneous branch-swap law, including an original slot1 fixed end. -/
theorem exists_native_oneFixed_O_presentation
    {data : MoleculeData} {wf : data.WellFormed}
    (tree : CutTree data wf) (terminal : TerminalComponent tree)
    (shape : (terminalData tree terminal).incidence.PieceIsThree Finset.univ Finset.univ)
    (copy : NonOwnerBondAt tree terminal)
    (original : (terminalData tree terminal).incidence.Definition73AtomBranchPresentationFamily) :
    ∃ (atom : (terminalData tree terminal).incidence.Atom)
      (presentations :
        (terminalData tree terminal).incidence.Definition73AtomBranchPresentationFamily)
      (side : Side),
      (terminalData tree terminal).incidence.atomCount = 1 ∧
      (∀ other : (terminalData tree terminal).incidence.Atom, other = atom) ∧
      (terminalData tree terminal).incidence.atomKind atom = .O ∧
      (∀ edge : (terminalData tree terminal).incidence.Edge,
        edge ∈ (terminalData tree terminal).incidence.fixedEndEdges ↔
          edge = (nativeFixed tree terminal copy).val) ∧
      (nativeFixed tree terminal copy).val =
        (if side = .bottom then (presentations atom).bottomEdgeAtSlot 0
          else (presentations atom).topEdgeAtSlot 0) ∧
      (nativeStar tree terminal copy).val =
        (if side = .bottom then (presentations atom).topEdgeAtSlot 0
          else (presentations atom).bottomEdgeAtSlot 0) ∧
      (∀ edge : (terminalData tree terminal).incidence.Edge,
        (terminalData tree terminal).incidence.IsBottomEnd edge ↔
          edge = (presentations atom).bottomEdgeAtSlot 0 ∨
            edge = (presentations atom).bottomEdgeAtSlot 1) ∧
      (∀ edge : (terminalData tree terminal).incidence.Edge,
        (terminalData tree terminal).incidence.IsTopEnd edge ↔
          edge = (presentations atom).topEdgeAtSlot 0 ∨
            edge = (presentations atom).topEdgeAtSlot 1) ∧
      (Direct (original atom) (presentations atom) ∨
        SimultaneouslySwapped (original atom) (presentations atom)) := by
  classical
  let selected : Finset (TerminalComponent tree) := {terminal}
  have three : ∀ t ∈ selected,
      (terminalData tree t).incidence.PieceIsThree Finset.univ Finset.univ := by
    intro t member
    have equal : t = terminal := Finset.mem_singleton.mp member
    subst t
    exact shape
  obtain ⟨atoms, ps, sides, H, _F, _R, ones, fixedShapes,
    slots, _forms, _injectiveF, _injectiveR, _disjoint⟩ :=
    ActualSelectedSingletonSlots.exists_selected_singleton_slots tree selected three
  let here : ↥selected := ⟨terminal, Finset.mem_singleton_self terminal⟩
  let atom := atoms here
  let p := ps here
  let side := sides here
  let presentations := Function.update original atom p
  have atAtom : presentations atom = p := Function.update_self atom p original
  have one : (terminalData tree terminal).incidence.atomCount = 1 := ones here
  have cardinal : Fintype.card (terminalData tree terminal).incidence.Atom = 1 := by
    simpa only [Identity.card] using one
  obtain ⟨_chosen, unique⟩ := Fintype.card_eq_one_iff.mp cardinal
  have onlyAtom (other : (terminalData tree terminal).incidence.Atom) : other = atom :=
    (unique other).trans (unique atom).symm
  obtain ⟨_event, witness, _class, _location, kind, pair, _native⟩ :=
    nativeFixed_spec tree terminal copy
  rw [onlyAtom witness] at kind pair
  have fixedH : (nativeFixed tree terminal copy).val = (H here).val :=
    (fixedShapes here _).mp (nativeFixed tree terminal copy).property
  have fixedShape (edge : (terminalData tree terminal).incidence.Edge) :
      edge ∈ (terminalData tree terminal).incidence.fixedEndEdges ↔
        edge = (nativeFixed tree terminal copy).val := by
    rw [fixedH]
    exact fixedShapes here edge
  have anchor : (nativeFixed tree terminal copy).val =
      (if side = .bottom then p.bottomEdgeAtSlot 0 else p.topEdgeAtSlot 0) :=
    fixedH.trans (slots here).1
  obtain ⟨bottom, top⟩ := terminal_singleton_end_shapes tree terminal one atom p
  have firstSerial : (terminalData tree terminal).incidence.SerialAt atom
      (p.bottomEdgeAtSlot 0) (p.topEdgeAtSlot 0) :=
    ⟨p.bottomEdgeAtSlot_incidence 0, p.topEdgeAtSlot_incidence 0,
      p.first_serial.2.2⟩
  have mate : (nativeStar tree terminal copy).val =
      (if side = .bottom then p.topEdgeAtSlot 0 else p.bottomEdgeAtSlot 0) := by
    cases hside : side with
    | bottom =>
        simp only [hside, ite_true] at anchor ⊢
        rw [anchor] at pair
        rcases pair.2.2 with forward | backward
        · exact (terminalWellFormed tree terminal).linePathWellFormed.oSerialNext_right_unique
            ⟨atom, kind, forward⟩ ⟨atom, kind, firstSerial⟩
        · exact False.elim
            ((terminalWellFormed tree terminal).linePathWellFormed.not_edgeAtAtomOnSide_top_of_bottomEnd
              ((bottom _).mpr (Or.inl rfl)) (by rw [pair.1]; simp)
              atom backward.2.1)
    | top =>
        simp only [hside, reduceCtorEq, ite_false] at anchor ⊢
        rw [anchor] at pair
        rcases pair.2.2 with forward | backward
        · exact False.elim
            ((terminalWellFormed tree terminal).linePathWellFormed.not_edgeAtAtomOnSide_bottom_of_topEnd
              ((top _).mpr (Or.inl rfl)) (by rw [pair.1]; simp)
              atom forward.1)
        · exact (terminalWellFormed tree terminal).linePathWellFormed.oSerialNext_left_unique
            ⟨atom, kind, backward⟩ ⟨atom, kind, firstSerial⟩
  refine ⟨atom, presentations, side, one, onlyAtom, kind, fixedShape, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [atAtom] using anchor
  · simpa only [atAtom] using mate
  · simpa only [atAtom] using bottom
  · simpa only [atAtom] using top
  · exact direct_or_simultaneouslySwapped
      (terminalWellFormed tree terminal).linePathWellFormed _ _

end

end Boltzmann.Molecule.ActualOneFixedOPresentation
