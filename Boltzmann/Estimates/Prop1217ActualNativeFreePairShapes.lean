module

public import Boltzmann.Estimates.Prop1217ActualFreePairShapes

/-!
# Produce the whole actual free shape of an original allowed piece

The atom equivalence identifies the complete native atom carrier with
the original selected set. The paired-shape bridge with no later deletion
therefore constructs its actual whole ThirtyThreeA shape. Together with
the singleton bridges this covers every allowed piece of the SAME tally.
All actual edge and empty-component carriers are retained.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents

/-- A selected original ThirtyThreeA piece produces the actual whole free
output shape, including the original intermediate Two condition. -/
theorem q1217_actual_native_free_thirtyThreeA
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    (A : Finset data.incidence.Atom)
    (shape : data.incidence.PieceIsThirtyThreeA Finset.univ A) :
    let F := generalCutOutputData data wf A true
    F.incidence.PieceIsThirtyThreeA Finset.univ Finset.univ := by
  intro F
  let atoms := generalCutOutputAtomEquiv data wf A true
  let decode := fun a : F.incidence.Atom => (atoms a).val
  have image : (Finset.univ.image decode : Finset data.incidence.Atom) = A := by
    ext a
    constructor
    · intro member
      obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp member
      exact of_decide_eq_true (atoms b).property
    · intro member
      let b := atoms.symm ⟨a, decide_eq_true member⟩
      exact Finset.mem_image.mpr ⟨b, Finset.mem_univ _, congrArg Subtype.val (atoms.apply_symm_apply _)⟩
  have contained : (Finset.univ : Finset F.incidence.Atom) ⊆
      Finset.univ.filter (fun a => decode a ∉ (∅ : Finset data.incidence.Atom)) := by
    simp only [Finset.notMem_empty, not_false_eq_true, Finset.filter_true, Finset.Subset.refl]
  have original : data.incidence.PieceIsThirtyThreeA (Finset.univ \ ∅) (Finset.univ.image decode) := by
    simpa only [Finset.sdiff_empty, image] using shape
  have actual := (q1217_actual_free_thirtyThreeA_iff data wf regular A ∅
    (Finset.empty_subset _) Finset.univ contained).mpr original
  simpa only [Finset.notMem_empty, not_false_eq_true, Finset.filter_true] using actual

/-- Each allowed original selected shape constructs the corresponding
allowed shape of its complete actual free output. -/
theorem q1217_actual_native_free_allowed_shape
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    (A : Finset data.incidence.Atom)
    (shape : data.incidence.PieceIsTwo Finset.univ A ∨ data.incidence.PieceIsThree Finset.univ A ∨
      data.incidence.PieceIsFour Finset.univ A ∨ data.incidence.PieceIsThirtyThreeA Finset.univ A) :
    let F := generalCutOutputData data wf A true
    F.incidence.PieceIsTwo Finset.univ Finset.univ ∨ F.incidence.PieceIsThree Finset.univ Finset.univ ∨
      F.incidence.PieceIsFour Finset.univ Finset.univ ∨ F.incidence.PieceIsThirtyThreeA Finset.univ Finset.univ := by
  intro F
  rcases shape with two | three | four | pair
  · exact Or.inl ((q1217_actual_native_free_singleton_shapes data wf regular A).1 two)
  · exact Or.inr (Or.inl ((q1217_actual_native_free_singleton_shapes data wf regular A).2.1 three))
  · exact Or.inr (Or.inr (Or.inl ((q1217_actual_native_free_singleton_shapes data wf regular A).2.2 four)))
  · exact Or.inr (Or.inr (Or.inr (q1217_actual_native_free_thirtyThreeA data wf regular A pair)))

end Boltzmann.HardSphere
