module

public import Boltzmann.Molecule.Definition93OrientedTwoAtomSchedule
public import Mathlib.Data.List.OfFn

/-!
# The literal outgoing two-atom bond forces F then G

Locked arXiv:2408.07818v3, Proposition 9.3(1), printed pages 78--79,
the outgoing j=3/j=4 orientations after fixing F's first bottom end.

The explicit original equality F.top(slot)=G.bottom0 forces every valid
original schedule to place F first and G second. The existing exhaustive
two-atom count is reused. The ordered atom readers and the exact List.ofFn
word are proved without changing either endpoint's top/bottom side.

No atom-kind, fixed-end, no-empty, chronological
layer, source law, contact, or integrability premise is added. This is a
finite schedule bridge, not an original source factorization or a symmetry
classification of all {33A} molecules.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OutgoingTwoAtomSchedule

open Classical

noncomputable section

/-- The actual original outgoing bond forces F=0 and G=1 in every supplied
schedule, retaining the exact dependent atomAt readers. -/
theorem schedule_indices_and_atoms
    {M : RawIncidence} (hpath : M.LinePathWellFormed)
    (schedule : M.Definition73AtomLinearization)
    (F G : M.Atom) (different : F ≠ G)
    (exhaustive : ∀ atom : M.Atom, atom = F ∨ atom = G)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (slot : Fin 2)
    (bond : (presentations F).topEdgeAtSlot slot =
      (presentations G).bottomEdgeAtSlot 0) :
    let two := OrientedTwoAtomSchedule.atomCount_eq_two F G different exhaustive
    (schedule.indexOf F).val = 0 ∧ (schedule.indexOf G).val = 1 ∧
      schedule.atomAt (Fin.cast two.symm (0 : Fin 2)) = F ∧
      schedule.atomAt (Fin.cast two.symm (1 : Fin 2)) = G := by
  let two := OrientedTwoAtomSchedule.atomCount_eq_two F G different exhaustive
  have ordered := schedule.indexOf_lt_of_topSlot_eq_bottomPort hpath presentations
    (presentations G).bottomFirst_mem bond
  have bound := (schedule.indexOf G).isLt
  have first : (schedule.indexOf F).val = 0 := by omega
  have second : (schedule.indexOf G).val = 1 := by omega
  refine ⟨first, second, ?_, ?_⟩
  · apply schedule.indexOf_injective
    rw [schedule.indexOf_atomAt]
    apply Fin.ext
    exact first.symm
  · apply schedule.indexOf_injective
    rw [schedule.indexOf_atomAt]
    apply Fin.ext
    exact second.symm

/-- The original full schedule word is exactly F followed by G. This is
the literal list consumed by the existing forward raw-state composition. -/
theorem schedule_list_eq
    {M : RawIncidence} (hpath : M.LinePathWellFormed)
    (schedule : M.Definition73AtomLinearization)
    (F G : M.Atom) (different : F ≠ G)
    (exhaustive : ∀ atom : M.Atom, atom = F ∨ atom = G)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (slot : Fin 2)
    (bond : (presentations F).topEdgeAtSlot slot =
      (presentations G).bottomEdgeAtSlot 0) :
    List.ofFn schedule.atomAt = [F, G] := by
  let two := OrientedTwoAtomSchedule.atomCount_eq_two F G different exhaustive
  have atoms := schedule_indices_and_atoms
    hpath schedule F G different exhaustive presentations slot bond
  calc
    _ = List.ofFn (fun index : Fin 2 =>
        schedule.atomAt (Fin.cast two.symm index)) :=
      List.ofFn_congr two schedule.atomAt
    _ = _ := by
      simp only [List.ofFn_succ, List.ofFn_zero]
      change [schedule.atomAt (Fin.cast two.symm (0 : Fin 2)),
        schedule.atomAt (Fin.cast two.symm (1 : Fin 2))] = [F, G]
      rw [atoms.2.2.1, atoms.2.2.2]

end

end Boltzmann.Molecule.OutgoingTwoAtomSchedule
