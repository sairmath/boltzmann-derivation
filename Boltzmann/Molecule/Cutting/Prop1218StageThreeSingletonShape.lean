module

public import Boltzmann.Molecule.Cutting.Prop1218StageThreeCurrentCutDeletion

/-!
# Original singleton shapes from the actual native state

Initial C-fixed status and the exact newly fixed port sets determine
later C-fixed status in the same two actual cuts. This comparison needs
no regularity and preserves the literal original port and its side.

The existing MONO property of the actual native state supplies local
same-side fixedness. Together with the original later degree it gives
an original singleton of shape Two, Three or Four. The native MONO
property is an input produced at reachable states by the earlier native
run theorem; no original MONO, shape, step or run certificate is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open OvSegment.GeneralCutLinePath OvSegment.GeneralCutRegular

variable {M : RawIncidence}

private theorem cPort_fixed_mono (N : RawIncidence)
    {S T : Finset N.Atom} {p : N.Port}
    (inside : T ⊆ S) (hC : N.atomKind (N.portAtom p) = .C)
    (fixed : N.portForm S p = .nonemptyEnd .fixed) :
    N.portForm T p = .nonemptyEnd .fixed := by
  classical
  by_cases intact : N.SegmentIntact T (N.portEdge p)
  · exact (N.portForm_of_intact intact).trans
      ((N.portForm_of_intact (intact.mono inside)).symm.trans fixed)
  · exact N.portForm_of_broken_cAtom intact hC

/-- A surviving C port has the original later fixed predicate after
the same actual complement cut and selected free cut. -/
theorem p1218_currentFreeCut_cPort_fixed_sdiff_iff
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (S A T : Finset M.Atom) (insideA : A ⊆ S) (insideT : T ⊆ A)
    {p : M.Port} (survives : M.portAtom p ∈ A \ T)
    (hC : M.atomKind (M.portAtom p) = .C) :
    let N0 := generalCutIncidence hpath hacyclic Sᶜ
    let N1 := generalCutIncidence (M := N0)
      (generalCutIncidence_linePathWellFormed hpath hacyclic Sᶜ)
      (generalCutIncidence_parentAcyclic hpath hacyclic Sᶜ) A
    N1.portForm (A \ T) p = .nonemptyEnd .fixed ↔
      M.portForm (S \ T) p = .nonemptyEnd .fixed := by
  classical
  let N0 := generalCutIncidence hpath hacyclic Sᶜ
  let path0 := generalCutIncidence_linePathWellFormed hpath hacyclic Sᶜ
  let acyclic0 := generalCutIncidence_parentAcyclic hpath hacyclic Sᶜ
  let N1 := generalCutIncidence path0 acyclic0 A
  change N1.portForm (A \ T) p = _ ↔ M.portForm (S \ T) p = _
  have selected : M.portAtom p ∈ A := (Finset.mem_sdiff.mp survives).1
  have currentForm : N0.portForm S p = N0.edgeForm (N0.portEdge p) :=
    N0.portForm_of_intact
      (p1218_currentCut_segmentIntact_on_remainder hpath hacyclic S (insideA selected))
  have currentFixed : N0.edgeForm (N0.portEdge p) = .nonemptyEnd .fixed ↔
      N0.portForm S p = .nonemptyEnd .fixed := by rw [currentForm]
  have initial : N1.portForm A p = .nonemptyEnd .fixed ↔
      M.portForm S p = .nonemptyEnd .fixed :=
    (p1218_selectedCut_fixed_iff path0 acyclic0 A selected).trans
      (currentFixed.trans
        (p1218_currentCut_cPort_fixed_iff hpath hacyclic S (insideA selected) hC))
  have events : (N1.newlyFixedPortsAt A (A \ T) (M.portAtom p) : Finset M.Port) =
      M.newlyFixedPortsAt S (S \ T) (M.portAtom p) :=
    p1218_currentFreeCut_newlyFixedPortsAt_sdiff
      hpath hacyclic S A T insideA insideT survives
  have membership : p ∈ N1.newlyFixedPortsAt A (A \ T) (M.portAtom p) ↔
      p ∈ M.newlyFixedPortsAt S (S \ T) (M.portAtom p) :=
    Iff.of_eq (congrArg (fun ports : Finset M.Port => p ∈ ports) events)
  by_cases fixed : M.portForm S p = .nonemptyEnd .fixed
  · constructor
    · intro _
      exact cPort_fixed_mono M Finset.sdiff_subset hC fixed
    · intro _
      exact cPort_fixed_mono N1 Finset.sdiff_subset hC (initial.mpr fixed)
  · have actualNotFixed : N1.portForm A p ≠ .nonemptyEnd .fixed :=
      fun actual => fixed (initial.mp actual)
    constructor
    · intro later
      have newly := (N1.mem_newlyFixedPortsAt A (A \ T) (M.portAtom p) p).mpr
        ⟨rfl, actualNotFixed, later⟩
      exact ((M.mem_newlyFixedPortsAt S (S \ T) (M.portAtom p) p).mp
        (membership.mp newly)).2.2
    · intro later
      have newly := (M.mem_newlyFixedPortsAt S (S \ T) (M.portAtom p) p).mpr
        ⟨rfl, fixed, later⟩
      exact ((N1.mem_newlyFixedPortsAt A (A \ T) (M.portAtom p) p).mp
        (membership.mpr newly)).2.2

/-- Native MONO and the transported degree classify the original
singleton. Only the same atom's local C-fixed-side condition is moved;
no MONO property of the whole original remainder is asserted. -/
theorem p1218_currentFreeCut_singleton_pieceShape
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts)
    (S A T D F : Finset M.Atom) (insideA : A ⊆ S) (insideT : T ⊆ A)
    {a : M.Atom} (survives : a ∈ A \ T) :
    let N0 := generalCutIncidence hpath hacyclic Sᶜ
    let N1 := generalCutIncidence (M := N0)
      (generalCutIncidence_linePathWellFormed hpath hacyclic Sᶜ)
      (generalCutIncidence_parentAcyclic hpath hacyclic Sᶜ) A
    N1.MonoDownProperty ⟨A \ T, D, F⟩ →
      M.PieceIsTwo (S \ T) {a} ∨ M.PieceIsThree (S \ T) {a} ∨
        M.PieceIsFour (S \ T) {a} := by
  classical
  let N0 := generalCutIncidence hpath hacyclic Sᶜ
  have path0 : N0.LinePathWellFormed :=
    generalCutIncidence_linePathWellFormed hpath hacyclic Sᶜ
  have acyclic0 : N0.ParentAcyclic :=
    generalCutIncidence_parentAcyclic hpath hacyclic Sᶜ
  have regular0 : N0.IsRegular := generalCutIncidence_isRegular hpath hacyclic Sᶜ hreg
  have top0 : N0.AtomsHaveTwoTopPorts :=
    generalCutIncidence_atomsHaveTwoTopPorts hpath hacyclic Sᶜ htop
  have bottom0 : N0.AtomsHaveTwoBottomPorts :=
    generalCutIncidence_atomsHaveTwoBottomPorts hpath hacyclic Sᶜ hbottom
  let N1 := generalCutIncidence path0 acyclic0 A
  have path1 : N1.LinePathWellFormed :=
    generalCutIncidence_linePathWellFormed path0 acyclic0 A
  have acyclic1 : N1.ParentAcyclic := generalCutIncidence_parentAcyclic path0 acyclic0 A
  have regular1 : N1.IsRegular := generalCutIncidence_isRegular path0 acyclic0 A regular0
  have top1 : N1.AtomsHaveTwoTopPorts :=
    generalCutIncidence_atomsHaveTwoTopPorts path0 acyclic0 A top0
  have bottom1 : N1.AtomsHaveTwoBottomPorts :=
    generalCutIncidence_atomsHaveTwoBottomPorts path0 acyclic0 A bottom0
  change N1.MonoDownProperty ⟨A \ T, D, F⟩ → _
  intro mono
  have originalSurvives : a ∈ S \ T :=
    Finset.mem_sdiff.mpr
      ⟨insideA (Finset.mem_sdiff.mp survives).1, (Finset.mem_sdiff.mp survives).2⟩
  have degree : N1.degreeIn (A \ T) a = M.degreeIn (S \ T) a :=
    p1218_currentFreeCut_degree_sdiff hpath hacyclic hreg S A T insideA insideT survives
  have nativeLower : 2 ≤ N1.degreeIn (A \ T) a :=
    N1.two_le_degreeIn_of_monoDownProperty path1 acyclic1 regular1 top1 bottom1 mono survives
  have lower : 2 ≤ M.degreeIn (S \ T) a := degree ▸ nativeLower
  have total := M.degreeIn_add_card_fixedPortsIn htop hbottom (S \ T) a
  rcases Nat.lt_or_ge (M.degreeIn (S \ T) a) 3 with belowThree | atLeastThree
  · have two : M.degreeIn (S \ T) a = 2 := by omega
    left
    refine ⟨a, rfl, M.pieceIsTwoAt_of_degreeIn_two
      hpath hacyclic hreg originalSurvives two ?_⟩
    intro hC
    have actualFixed (p : M.Port) (owner : M.portAtom p = a)
        (fixed : M.portForm (S \ T) p = .nonemptyEnd .fixed) :
        N1.portForm (A \ T) p = .nonemptyEnd .fixed :=
      (p1218_currentFreeCut_cPort_fixed_sdiff_iff hpath hacyclic S A T insideA insideT
        (by rw [owner]; exact survives) (by rw [owner]; exact hC)).mpr fixed
    by_cases chosen : a ∈ D \ F
    · refine ⟨.bottom, fun p owner fixed => ?_⟩
      cases side : M.portSide p with
      | bottom => rfl
      | top =>
          have inFocus : N1.portAtom p ∈ D \ F := by
            change M.portAtom p ∈ D \ F
            rw [owner]
            exact chosen
          have kind : N1.atomKind (N1.portAtom p) = .C := by
            change M.atomKind (M.portAtom p) = .C
            rw [owner]
            exact hC
          exact False.elim (mono.1 p inFocus kind side (actualFixed p owner fixed))
    · refine ⟨.top, fun p owner fixed => ?_⟩
      cases side : M.portSide p with
      | top => rfl
      | bottom =>
          have outside : N1.portAtom p ∈ (A \ T) \ (D \ F) := by
            change M.portAtom p ∈ (A \ T) \ (D \ F)
            rw [owner]
            exact Finset.mem_sdiff.mpr ⟨survives, chosen⟩
          have kind : N1.atomKind (N1.portAtom p) = .C := by
            change M.atomKind (M.portAtom p) = .C
            rw [owner]
            exact hC
          exact False.elim (mono.2 p outside kind side (actualFixed p owner fixed))
  · rcases Nat.lt_or_ge (M.degreeIn (S \ T) a) 4 with belowFour | atLeastFour
    · have three : M.degreeIn (S \ T) a = 3 := by omega
      exact Or.inr (Or.inl (M.pieceIsThree_of_degreeIn_eq_three hpath hreg three))
    · have four : M.degreeIn (S \ T) a = 4 := by omega
      exact Or.inr (Or.inr (M.pieceIsFour_of_degreeIn_eq_four hpath hreg four))

end Boltzmann.Molecule.RawIncidence
