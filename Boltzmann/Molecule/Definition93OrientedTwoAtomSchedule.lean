module

public import Boltzmann.Molecule.Definition73AtomLinearization
public import Boltzmann.Molecule.Definition73SharedBondReadAfterWrite

/-!
# The original oriented two-atom carrier forces its exact schedule

Locked arXiv:2408.07818v3, Proposition 9.3(1),
printed pages 78--79, the literal j=2 carrier behind (9.26).

The exhaustive original carrier {F,G} and distinctness prove atomCount=2.
The literal G.top(slot)=F.bottom1 bond forces the ORIGINAL child-to-parent
schedule G=0 and F=1. This holds for any supplied valid linearization,
not only a chosen schedule. Neither chronological/layer order, atom kind,
no-empty assumption, fixed-end shape nor a source measure is substituted
for the actual parent order. Both exact atomAt readbacks are included for
the two-step actual backward recursion. No cut/source identity is claimed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OrientedTwoAtomSchedule

open Classical

noncomputable section

/-- The original atom count follows from the actual exhaustive two-atom
carrier, not from a shape-class name or a supplied counting equality. -/
theorem atomCount_eq_two
    {M : RawIncidence} (F G : M.Atom) (different : F ≠ G)
    (exhaustive : ∀ atom : M.Atom, atom = F ∨ atom = G) :
    M.atomCount = 2 := by
  have allAtoms : (Finset.univ : Finset M.Atom) = {F, G} := by
    ext atom
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact exhaustive atom
  have card : Fintype.card M.Atom = 2 := by
    rw [← Finset.card_univ, allAtoms, Finset.card_pair different]
  simpa only [Identity.card] using card

/-- Every actual schedule places G first and F second, with exact ordered
atom readbacks. The common edge retains its original top/bottom sides. -/
theorem schedule_indices_and_atoms
    {M : RawIncidence} (hpath : M.LinePathWellFormed)
    (schedule : M.Definition73AtomLinearization)
    (F G : M.Atom) (different : F ≠ G)
    (exhaustive : ∀ atom : M.Atom, atom = F ∨ atom = G)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (slot : Fin 2)
    (bond : (presentations G).topEdgeAtSlot slot =
      (presentations F).bottomEdgeAtSlot 1) :
    let two := atomCount_eq_two F G different exhaustive
    (schedule.indexOf G).val = 0 ∧ (schedule.indexOf F).val = 1 ∧
      schedule.atomAt (Fin.cast two.symm (0 : Fin 2)) = G ∧
      schedule.atomAt (Fin.cast two.symm (1 : Fin 2)) = F := by
  let two := atomCount_eq_two F G different exhaustive
  have ordered := schedule.indexOf_lt_of_topSlot_eq_bottomPort hpath presentations
    (presentations F).bottomSecond_mem bond
  have bound := (schedule.indexOf F).isLt
  have first : (schedule.indexOf G).val = 0 := by omega
  have second : (schedule.indexOf F).val = 1 := by omega
  refine ⟨first, second, ?_, ?_⟩
  · apply schedule.indexOf_injective
    rw [schedule.indexOf_atomAt]
    apply Fin.ext
    exact first.symm
  · apply schedule.indexOf_injective
    rw [schedule.indexOf_atomAt]
    apply Fin.ext
    exact second.symm

end

end Boltzmann.Molecule.OrientedTwoAtomSchedule
