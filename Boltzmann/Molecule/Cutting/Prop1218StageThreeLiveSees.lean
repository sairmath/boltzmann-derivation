module

public import Boltzmann.Molecule.Cutting.Prop1218StageThreeSingletonShape

/-!
# Original live visibility from the same actual cuts

Actual cut parent paths reflect to strict original parent paths. Together
with original maximal-class membership, this preserves the direction of
visibility from the same literal port, including O ports.

A live sight line after the complement cut and the selected free cut
cannot come from an affected original class: its retained owner would
then lie in the complement selection. Exact unaffected carriers and the
selected deletion comparison recover original live visibility.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open OvSegment AffectedSegmentPorts GeneralCutRaw GeneralCutLinePath
open GeneralCutParent GeneralCutSelection

variable {M : RawIncidence}

private theorem generalCut_seesAtom_original
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (selection : Finset M.Atom) {p : M.Port} {b : M.Atom} :
    let N := generalCutIncidence hpath hacyclic selection
    N.SeesAtom p b → M.SeesAtom p b := by
  classical
  let N := generalCutIncidence hpath hacyclic selection
  have path : N.LinePathWellFormed :=
    generalCutIncidence_linePathWellFormed hpath hacyclic selection
  change N.SeesAtom p b → _
  intro sees
  obtain ⟨q, owner, same⟩ := (N.mem_segmentAtoms _ b).mp
    (N.mem_segmentAtoms_of_seesAtom sees)
  have classes := ActualCutClassReflection.originalClass_eq_of_same
    hpath hacyclic selection same
  rw [ActualCutClassReflection.originalClass_port,
    ActualCutClassReflection.originalClass_port] at classes
  have originalSame : M.SameMaximalOvSegment (M.portEdge p) (M.portEdge q) :=
    (M.maximalOvSegmentEdges_eq_iff _ _).mp (congrArg Subtype.val classes)
  have member : b ∈ M.segmentAtoms (M.portEdge p) :=
    (M.mem_segmentAtoms _ b).mpr ⟨q, owner, originalSame⟩
  cases side : M.portSide p with
  | bottom =>
      have nativeOrder : N.Precedes b (N.portAtom p) :=
        N.precedes_of_seesAtom_bottom path side sees
      have originalOrder : M.Precedes b (M.portAtom p) :=
        generalCutRaw_transGen_parent_original hpath hacyclic selection
          (M.portAtom p) b nativeOrder
      have different : b ≠ M.portAtom p := by
        intro equal
        rw [equal] at originalOrder
        exact hacyclic.precedes_irrefl _ originalOrder
      rcases M.seesAtom_or_serial_of_bottom hpath side member different with result |
        ⟨other, sameOwner, otherSide, _, otherSees⟩
      · exact result
      · have reverse := M.precedes_of_seesAtom_top hpath otherSide otherSees
        rw [sameOwner] at reverse
        exact False.elim (hacyclic.precedes_asymm originalOrder reverse)
  | top =>
      have nativeOrder : N.Precedes (N.portAtom p) b :=
        N.precedes_of_seesAtom_top path side sees
      have originalOrder : M.Precedes (M.portAtom p) b :=
        generalCutRaw_transGen_parent_original hpath hacyclic selection
          b (M.portAtom p) nativeOrder
      have different : b ≠ M.portAtom p := by
        intro equal
        rw [equal] at originalOrder
        exact hacyclic.precedes_irrefl _ originalOrder
      rcases M.seesAtom_or_serial_of_top hpath hacyclic side member different with result |
        ⟨other, sameOwner, otherSide, _, otherSees⟩
      · exact result
      · have reverse := M.precedes_of_seesAtom_bottom hpath otherSide otherSees
        rw [sameOwner] at reverse
        exact False.elim (hacyclic.precedes_asymm originalOrder reverse)

/-- A live native sight line reflects to original live visibility from
the same literal port. No original live or directional certificate is assumed. -/
theorem p1218_currentFreeCut_live_seesAtom
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (S A T : Finset M.Atom) (insideA : A ⊆ S) (insideT : T ⊆ A)
    {p : M.Port} {b : M.Atom} :
    let N0 := generalCutIncidence hpath hacyclic Sᶜ
    let N1 := generalCutIncidence (M := N0)
      (generalCutIncidence_linePathWellFormed hpath hacyclic Sᶜ)
      (generalCutIncidence_parentAcyclic hpath hacyclic Sᶜ) A
    N1.SegmentIntact (A \ T) (N1.portEdge p) →
      N1.SeesAtom p b →
        M.SegmentIntact (S \ T) (M.portEdge p) ∧ M.SeesAtom p b := by
  classical
  let N0 := generalCutIncidence hpath hacyclic Sᶜ
  have path0 : N0.LinePathWellFormed :=
    generalCutIncidence_linePathWellFormed hpath hacyclic Sᶜ
  have acyclic0 : N0.ParentAcyclic :=
    generalCutIncidence_parentAcyclic hpath hacyclic Sᶜ
  let N1 := generalCutIncidence path0 acyclic0 A
  change N1.SegmentIntact (A \ T) (N1.portEdge p) → N1.SeesAtom p b → _
  intro intact sees
  have sees0 : N0.SeesAtom p b :=
    generalCut_seesAtom_original path0 acyclic0 A sees
  have originalSees : M.SeesAtom p b :=
    generalCut_seesAtom_original hpath hacyclic Sᶜ sees0
  have survives : M.portAtom p ∈ A \ T := intact (N1.portAtom_mem_segmentAtoms p)
  have selected : M.portAtom p ∈ A := (Finset.mem_sdiff.mp survives).1
  have retained : M.portAtom p ∈ S := insideA selected
  have currentBond : N0.edgeForm (N0.portEdge p) = .bond :=
    N0.edgeForm_eq_bond_of_seesAtom path0 sees0
  have originalBond : M.edgeForm (M.portEdge p) = .bond :=
    M.edgeForm_eq_bond_of_seesAtom hpath originalSees
  have unaffected : ¬ OriginalClassAffected hpath Sᶜ
      (M.maximalOvSegmentOf (M.portEdge p)) := by
    intro affected
    have portAffected : OriginalPortAffected hpath Sᶜ p := ⟨originalBond, affected⟩
    let block : AffectedOriginalPortBlocks hpath Sᶜ :=
      ⟨⟨M.maximalOvSegmentOf (M.portEdge p), affected⟩,
        affectedPortInCanonicalSegment hpath Sᶜ p portAffected⟩
    have incident := generalCutRaw_portEdge_affected hpath hacyclic Sᶜ block
    have namedBond : (generalCutRaw hpath hacyclic Sᶜ).edgeForm
        (generalCutEdgeNaming hpath hacyclic Sᶜ
          (Sum.inr ⟨block.1, affectedClassPortEdge hpath hacyclic Sᶜ block.1 block.2⟩))
        = .bond := by
      rw [← incident]
      exact currentBond
    have removed := generalCutRaw_affected_bond_port_selected hpath hacyclic Sᶜ
      block.1 (affectedClassPortEdge hpath hacyclic Sᶜ block.1 block.2)
      namedBond p incident
    exact (Finset.mem_compl.mp removed) retained
  have carrier : (N0.segmentAtoms (N0.portEdge p) : Finset M.Atom) =
      M.segmentAtoms (M.portEdge p) :=
    ActualNestedConsumedMask.cut_segmentAtoms hpath hacyclic Sᶜ p unaffected
  have closed : N0.SegmentIntact S (N0.portEdge p) :=
    p1218_currentCut_segmentIntact_on_remainder hpath hacyclic S retained
  have noT : N0.SegmentIntact (Finset.univ \ T) (N0.portEdge p) :=
    (p1218_selectedCut_segmentIntact_sdiff_iff path0 acyclic0 A T insideT selected).mp intact
  refine ⟨?_, originalSees⟩
  intro atom member
  have currentMember : atom ∈ N0.segmentAtoms (N0.portEdge p) := by
    rw [carrier]
    exact member
  exact Finset.mem_sdiff.mpr
    ⟨closed currentMember, (Finset.mem_sdiff.mp (noT currentMember)).2⟩

end Boltzmann.Molecule.RawIncidence
