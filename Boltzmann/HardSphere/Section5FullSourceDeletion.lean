module

public import Boltzmann.HardSphere.Equation588CandidateMoleculeData
public import Boltzmann.Molecule.ODeletionFullNormalization

/-!
# Complete O-deletion for the original full Figure-11 source

The literal gluing has only surviving original edges, new bonds and empty
edges. Full original pieces therefore give a full original whole. Reuse the
existing complete-deletion theorem on that whole and every original piece.
No deletion chain is supplied as a premise and no carrier is changed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section15StructuralEngine
open Classical Boltzmann.Molecule
noncomputable section

variable {parameters : Proposition325Parameters}
variable {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}

/-- Gluing original pieces without fixed ends cannot introduce a fixed
end: surviving forms are inherited, while new slots are bonds or empty. -/
theorem equation588CandidateMoleculeData_isFull
    (sequence : Section15StructuralSequence parameters ell H)
    (full : ∀ piece, (sequence.pieces piece).1.data.IsFull) :
    (equation588CandidateMoleculeData sequence).IsFull := by
  apply (RawIncidence.isFull_iff_no_fixedEnd _).mpr
  intro edge fixed
  obtain ⟨slot, rfl⟩ := (equation588GlobalEdgeSlotEquivIdentity sequence).surjective edge
  change (equation588CandidateRawIncidence sequence).edgeForm _ = _ at fixed
  rw [equation588CandidateRawIncidence_edgeForm_naming] at fixed
  rcases slot with original | bond | empty
  · exact (RawIncidence.isFull_iff_no_fixedEnd _).mp (full original.1.1) original.1.2 fixed
  · cases fixed
  · cases fixed

/-- Every original full piece has a genuine complete O-deletion, from the
already proved full-molecule normalization theorem. The choice is fixed
before physical inputs, queries or support witnesses are considered. -/
def section5FullSourcePieceDeletion
    (sequence : Section15StructuralSequence parameters ell H)
    (full : ∀ piece, (sequence.pieces piece).1.data.IsFull)
    (piece : PositiveCumulantLayerIndex ell.1) :
    AllODeletedCMolecule (sequence.pieces piece).1.data :=
  Classical.choice (allODeletedCMolecule_nonempty_of_isFull _
    (sequence.pieces piece).1.wellFormed (full piece))

/-- The SAME original full glued molecule has a genuine complete
O-deletion, with its original particles, roots, links and layers. -/
def section5FullSourceWholeDeletion
    (sequence : Section15StructuralSequence parameters ell H)
    (full : ∀ piece, (sequence.pieces piece).1.data.IsFull) :
    AllODeletedCMolecule (equation588CandidateMoleculeData sequence) :=
  Classical.choice (allODeletedCMolecule_nonempty_of_isFull _
    (equation588CandidateMoleculeData_wellFormed sequence)
    (equation588CandidateMoleculeData_isFull sequence full))

end
end Boltzmann.HardSphere.Section15StructuralEngine
