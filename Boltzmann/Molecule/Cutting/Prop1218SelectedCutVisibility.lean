module

public import Boltzmann.Molecule.Cutting.Prop1218StageThreeSelectedCutClasses
public import Boltzmann.Molecule.Cutting.RunDecomposition

/-!
# Exact selected visibility under the actual free cut

The actual selected segment contains precisely its original selected atoms.
Its parent paths reflect to strict original paths. These two proved facts
preserve visibility in both directions, including at O ports and inherited
ends, without replacing a contracted bond by an original one-step bond.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open OvSegment.GeneralCutLinePath OvSegment.GeneralCutParent

variable {M : RawIncidence}

/-- Between selected atoms the actual free cut preserves the visibility
from the same literal port in both directions. -/
theorem p1218_selectedCut_seesAtom_iff
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (A : Finset M.Atom) {p : M.Port} {b : M.Atom}
    (selected : M.portAtom p ∈ A) (targetSelected : b ∈ A) :
    let N := generalCutIncidence hpath hacyclic A
    N.SeesAtom p b ↔ M.SeesAtom p b := by
  classical
  let N := generalCutIncidence hpath hacyclic A
  have path : N.LinePathWellFormed := generalCutIncidence_linePathWellFormed hpath hacyclic A
  have acyclic : N.ParentAcyclic := generalCutIncidence_parentAcyclic hpath hacyclic A
  have reflectOrder {a b : M.Atom} (order : N.Precedes a b) : M.Precedes a b :=
    generalCutRaw_transGen_parent_original hpath hacyclic A b a order
  have membership : b ∈ N.segmentAtoms (N.portEdge p) ↔
      b ∈ M.segmentAtoms (M.portEdge p) := by
    have carrier : (N.segmentAtoms (N.portEdge p) : Finset M.Atom) =
        M.segmentAtoms (M.portEdge p) ∩ A :=
      p1218_selectedCut_segmentAtoms hpath hacyclic A selected
    change b ∈ (N.segmentAtoms (N.portEdge p) : Finset M.Atom) ↔ _
    rw [carrier]
    exact ⟨fun h => (Finset.mem_inter.mp h).1,
      fun h => Finset.mem_inter.mpr ⟨h, targetSelected⟩⟩
  change N.SeesAtom p b ↔ M.SeesAtom p b
  constructor
  · intro sees
    have member := membership.mp (N.mem_segmentAtoms_of_seesAtom sees)
    cases side : M.portSide p with
    | bottom =>
        have order : M.Precedes b (M.portAtom p) :=
          reflectOrder (N.precedes_of_seesAtom_bottom path side sees)
        have different : b ≠ M.portAtom p := by
          intro equal
          rw [equal] at order
          exact hacyclic.precedes_irrefl _ order
        rcases M.seesAtom_or_serial_of_bottom hpath side member different with visible |
          ⟨q, owner, qSide, _, reverse⟩
        · exact visible
        · have reverseOrder := M.precedes_of_seesAtom_top hpath qSide reverse
          rw [owner] at reverseOrder
          exact False.elim (hacyclic.precedes_asymm order reverseOrder)
    | top =>
        have order : M.Precedes (M.portAtom p) b :=
          reflectOrder (N.precedes_of_seesAtom_top path side sees)
        have different : b ≠ M.portAtom p := by
          intro equal
          rw [equal] at order
          exact hacyclic.precedes_irrefl _ order
        rcases M.seesAtom_or_serial_of_top hpath hacyclic side member different with visible |
          ⟨q, owner, qSide, _, reverse⟩
        · exact visible
        · have reverseOrder := M.precedes_of_seesAtom_bottom hpath qSide reverse
          rw [owner] at reverseOrder
          exact False.elim (hacyclic.precedes_asymm order reverseOrder)
  · intro sees
    have member := membership.mpr (M.mem_segmentAtoms_of_seesAtom sees)
    cases side : M.portSide p with
    | bottom =>
        have order := M.precedes_of_seesAtom_bottom hpath side sees
        have different : b ≠ N.portAtom p := by
          intro equal
          change b = M.portAtom p at equal
          rw [equal] at order
          exact hacyclic.precedes_irrefl _ order
        rcases N.seesAtom_or_serial_of_bottom path side member different with visible |
          ⟨q, owner, qSide, _, reverse⟩
        · exact visible
        · have reverseOrder := reflectOrder (N.precedes_of_seesAtom_top path qSide reverse)
          change M.portAtom q = M.portAtom p at owner
          change M.Precedes (M.portAtom q) b at reverseOrder
          rw [owner] at reverseOrder
          exact False.elim (hacyclic.precedes_asymm order reverseOrder)
    | top =>
        have order := M.precedes_of_seesAtom_top hpath side sees
        have different : b ≠ N.portAtom p := by
          intro equal
          change b = M.portAtom p at equal
          rw [equal] at order
          exact hacyclic.precedes_irrefl _ order
        rcases N.seesAtom_or_serial_of_top path acyclic side member different with visible |
          ⟨q, owner, qSide, _, reverse⟩
        · exact visible
        · have reverseOrder := reflectOrder (N.precedes_of_seesAtom_bottom path qSide reverse)
          change M.portAtom q = M.portAtom p at owner
          change M.Precedes b (M.portAtom q) at reverseOrder
          rw [owner] at reverseOrder
          exact False.elim (hacyclic.precedes_asymm order reverseOrder)

end Boltzmann.Molecule.RawIncidence
