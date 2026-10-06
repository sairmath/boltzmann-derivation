module

public import Boltzmann.Molecule.Definition317RelativeActualPrefixPairs
public import Boltzmann.Molecule.ComponentRestrictionLineGraph

/-!
# Actual event matching retains every original line incidence

With the same original physical labels, the exact candidate/actual event
bijection preserves and reflects membership on EACH original particle line.
Consequently it gives the exact retained/actual strict-past atom count on
each line, without identifying repeated-pair atoms or changing the clocks.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Definition317RelativeActualLineEvents
open Classical Boltzmann.HardSphere
open Definition317RelativeActualPrefixEvents Definition317RelativeActualPrefixPairs
open scoped NNReal
noncomputable section

variable {d : ℕ} {ambient : MoleculeData} {epsilon : ℝ} {tau query : ℝ≥0}
variable {labels : NormalizedLineLabeling ambient.incidence}
variable {gamma : RawTrajectory d ambient.incidence.lineCount}
variable (admissible : AdmissibleTrajectory epsilon gamma)
variable {candidate : CompletedPrescribedCMoleculeReductionCandidate epsilon
  (historyFreeContinuation (restrictTrajectory gamma query)) tau query}
variable {completed : AtomSubmolecule ambient}
variable (relative : CompletedPrescribedCandidateSubmoleculeRealization labels candidate completed)
variable (whole : AssociatedTopologicalReduction ambient epsilon gamma tau)
variable (onlyC : ambient.IsCMolecule) (bounded : query ≤ associatedTransportTime ambient tau)

/-- The exact event map preserves and reflects every original line
incidence when the original physical labels agree. No atom identity or
candidate descendant-closure hypothesis is required. -/
theorem atomEquivActualCompleted_onLine_iff
    (named : whole.lineParticleEquiv = labels)
    (atom : RetainedSubmoleculeAtom ambient completed) (line : ambient.incidence.Line) :
    ambient.incidence.AtomOnLine
        (atomEquivActualCompleted admissible relative whole onlyC bounded atom).1 line ↔
      ambient.incidence.AtomOnLine atom.1 line := by
  have physical := atomEquivActualCompleted_physicalEndpoints admissible relative whole onlyC bounded atom
  rw [named] at physical
  have endpoints := Sym2.map.injective labels.injective physical
  rw [← ambient.incidence.mem_lineEndpoints_iff_atomOnLine whole.moleculeWellFormed.linePathWellFormed
      whole.moleculeWellFormed.atomsHaveTwoTopPorts whole.moleculeWellFormed.atomsHaveTwoBottomPorts,
    ← ambient.incidence.mem_lineEndpoints_iff_atomOnLine relative.submoleculeRealization.ambientWellFormed.linePathWellFormed
      relative.submoleculeRealization.ambientWellFormed.atomsHaveTwoTopPorts
      relative.submoleculeRealization.ambientWellFormed.atomsHaveTwoBottomPorts,
    endpoints]

include admissible relative onlyC bounded in
/-- Each original particle line has exactly as many retained candidate
atoms as actual original atoms strictly before the query. This is induced
by the exact event bijection and physical line incidence, not an assumed
per-line count or an equality of the two atom sets. -/
theorem card_retained_atoms_on_line_eq_actual
    (named : whole.lineParticleEquiv = labels) (line : ambient.incidence.Line) :
    (completed ∩ ambient.incidence.atomsOnLine line).card =
      (whole.completedBefore query ∩ ambient.incidence.atomsOnLine line).card := by
  let events := atomEquivActualCompleted admissible relative whole onlyC bounded
  have onLine (atom : RetainedSubmoleculeAtom ambient completed) :
      (events atom).1 ∈ ambient.incidence.atomsOnLine line ↔ atom.1 ∈ ambient.incidence.atomsOnLine line := by
    simp only [ambient.incidence.mem_atomsOnLine]
    exact atomEquivActualCompleted_onLine_iff admissible relative whole onlyC bounded named atom line
  apply Finset.card_bij (fun atom member => (events ⟨atom, (Finset.mem_inter.mp member).1⟩).1)
  · intro atom member
    exact Finset.mem_inter.mpr ⟨(events ⟨atom, (Finset.mem_inter.mp member).1⟩).2,
      (onLine ⟨atom, (Finset.mem_inter.mp member).1⟩).mpr (Finset.mem_inter.mp member).2⟩
  · intro first firstMember second secondMember equal
    exact congrArg Subtype.val (events.injective (Subtype.ext equal))
  · intro atom member
    let original := events.symm ⟨atom, (Finset.mem_inter.mp member).1⟩
    have matched : (events original).1 = atom :=
      congrArg Subtype.val (events.apply_symm_apply ⟨atom, (Finset.mem_inter.mp member).1⟩)
    have originalOn : original.1 ∈ ambient.incidence.atomsOnLine line := by
      apply (onLine original).mp
      rw [matched]
      exact (Finset.mem_inter.mp member).2
    exact ⟨original.1, Finset.mem_inter.mpr ⟨original.2, originalOn⟩, matched⟩

end
end Boltzmann.Molecule.Definition317RelativeActualLineEvents
