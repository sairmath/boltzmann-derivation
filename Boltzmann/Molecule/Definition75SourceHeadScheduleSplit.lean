module

public import Boltzmann.Molecule.Definition75RetainedRawKernelComposition

/-!
# Proposition 7.5: exact original source head and retained schedule lists

Locked source: arXiv:2408.07818v3, Proposition 7.5, printed pages 65--67,
the smallest-atom step preceding (7.14). The literal original source
schedule is its actual removed head followed by the pulled inherited target
schedule, in order. The source atom kind is not retagged in this equality.
This list identity alone does not identify source and pulled presentations
or assert a kernel, time-domain, or physical-indicator factorization.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical

noncomputable section

namespace Definition75SmallestAtomRemovalInput

variable {source : MoleculeData}
  (input : Definition75SmallestAtomRemovalInput source)

/-- The complete ordered source atom list is exactly its current head and
the original retained atoms in the inherited target order. This includes a
singleton source, where the retained list is empty. -/
theorem sourceScheduleAtomList_eq_head_cons_retained :
    List.ofFn input.schedule.atomAt =
      input.currentAtom :: (List.ofFn input.inheritedTargetSchedule.atomAt).map
        (fun atom ↦ (input.retainedAtomEquiv.symm atom).1) := by
  rw [input.retainedInheritedScheduleAtomList_eq_positiveSourceIndices]
  rw [List.ofFn_congr input.deletionTarget_atomCount_add_one.symm, List.ofFn_succ]
  apply congrArg₂ List.cons
  · change input.schedule.atomAt _ = input.schedule.atomAt input.index
    apply congrArg input.schedule.atomAt
    apply Fin.ext
    exact input.index_zero.symm
  · congr 1

/-- Applying any actual source atom reader preserves the literal head/tail
list equality. No equality of only counts or underlying sets is used. -/
theorem sourceScheduledReaderList_eq_head_cons_retained
    {Value : Type*} (reader : source.incidence.Atom → Value) :
    (List.ofFn input.schedule.atomAt).map reader =
      reader input.currentAtom ::
        (List.ofFn input.inheritedTargetSchedule.atomAt).map
          (fun atom ↦ reader (input.retainedAtomEquiv.symm atom).1) := by
  rw [input.sourceScheduleAtomList_eq_head_cons_retained]
  simp only [List.map_cons, List.map_map, Function.comp_def]

end Definition75SmallestAtomRemovalInput

end

end Boltzmann.Molecule
