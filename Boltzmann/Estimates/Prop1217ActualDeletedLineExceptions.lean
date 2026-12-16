module

public import Boltzmann.Estimates.Prop1213ActualPrefixExactCounts

/-!
# Literal deleted-line exceptions of an actual O-prefix

Read the missing atoms from the complement of the SAME trace's retained
atom embedding, rather than an auxiliary refinement's deleted field.
Their number is exactly the actual step count. Each original atom meets
two lines, so at most twice the step count of actual transported lines
contain a deleted atom. This supplies the deletion part of the partner
exception inventory; it is not the full connection-exception bound of
Proposition 12.9(8).
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule

/-- The actual original atoms missing after the supplied surgery prefix. -/
noncomputable def q1217ActualPrefixDeletedAtoms {source target : MoleculeData}
    (trace : ODeletionPrefix source target) : Finset source.incidence.Atom :=
  Finset.univ \ Finset.univ.map trace.retainedAtomEmbedding

/-- The missing original atoms count exactly the genuine deletion steps. -/
theorem q1217_actual_prefix_deleted_card {source target : MoleculeData}
    (trace : ODeletionPrefix source target) : (q1217ActualPrefixDeletedAtoms trace).card = trace.stepCount := by
  have partition := Finset.card_sdiff_add_card_eq_card
    (Finset.subset_univ (Finset.univ.map trace.retainedAtomEmbedding))
  rw [Finset.card_map, Finset.card_univ, Finset.card_univ] at partition
  have actual := q1213_actual_prefix_total_atom_count trace
  change (Finset.univ \ Finset.univ.map trace.retainedAtomEmbedding).card = trace.stepCount
  omega

/-- Actual target line identities whose original line contains a missing
original atom, transported by the SAME surgery line equivalence. -/
noncomputable def q1217ActualPrefixDeletedLines {source target : MoleculeData}
    (trace : ODeletionPrefix source target) : Finset target.incidence.Line :=
  ((q1217ActualPrefixDeletedAtoms trace).biUnion source.incidence.linesAtAtom).map trace.lineEquiv.toEmbedding

/-- Every deletion contributes at most its two original particle lines,
including lines which the actual surgery makes completely empty. -/
theorem q1217_actual_prefix_deleted_lines_card {source target : MoleculeData}
    (trace : ODeletionPrefix source target) : (q1217ActualPrefixDeletedLines trace).card ≤ 2 * trace.stepCount := by
  rw [q1217ActualPrefixDeletedLines, Finset.card_map]
  have count := Finset.card_biUnion_le_card_mul (q1217ActualPrefixDeletedAtoms trace)
    source.incidence.linesAtAtom 2 (fun atom _ => le_of_eq
      (source.incidence.card_linesAtAtom trace.source_wellFormed.linePathWellFormed
        trace.source_wellFormed.atomsHaveTwoTopPorts trace.source_wellFormed.atomsHaveTwoBottomPorts atom))
  simpa only [q1217_actual_prefix_deleted_card, Nat.mul_comm] using count

/-- If a line met an original atom region but its actual transported line
meets none of the retained atoms from that region, it contains an actual
deleted atom. The conclusion uses the unchanged original atom decoder. -/
theorem q1217_actual_prefix_missing_line_is_deleted {source target : MoleculeData}
    (trace : ODeletionPrefix source target) (A : Finset source.incidence.Atom)
    (line : source.incidence.Line) (original : source.incidence.LineIntersectsAtomSet A line)
    (missing : ¬ ∃ atom : target.incidence.Atom,
      trace.retainedAtomEmbedding atom ∈ A ∧ target.incidence.AtomOnLine atom (trace.lineEquiv line)) :
    trace.lineEquiv line ∈ q1217ActualPrefixDeletedLines trace := by
  obtain ⟨atom, inA, onLine⟩ := original
  apply Finset.mem_map.mpr
  refine ⟨line, Finset.mem_biUnion.mpr ⟨atom, ?_, (source.incidence.mem_linesAtAtom atom line).mpr onLine⟩, rfl⟩
  apply Finset.mem_sdiff.mpr
  refine ⟨Finset.mem_univ _, ?_⟩
  intro retained
  obtain ⟨current, _, same⟩ := Finset.mem_map.mp retained
  apply missing
  refine ⟨current, same.symm ▸ inA, ?_⟩
  exact (trace.atomOnLine_retainedAtomEmbedding_iff current line).mpr (same.symm ▸ onLine)

/-- Count the actual missing-line filter directly, without a supplied
exception inventory or cardinality hypothesis. -/
theorem q1217_actual_prefix_missing_line_count {source target : MoleculeData}
    (trace : ODeletionPrefix source target) (A : Finset source.incidence.Atom) :
    (Finset.univ.filter fun line : target.incidence.Line =>
      source.incidence.LineIntersectsAtomSet A (trace.lineEquiv.symm line) ∧
      ¬ ∃ atom : target.incidence.Atom,
        trace.retainedAtomEmbedding atom ∈ A ∧ target.incidence.AtomOnLine atom line).card ≤
      2 * trace.stepCount := by
  apply (Finset.card_le_card ?_).trans (q1217_actual_prefix_deleted_lines_card trace)
  intro line member
  obtain ⟨original, missing⟩ := (Finset.mem_filter.mp member).2
  have deleted := q1217_actual_prefix_missing_line_is_deleted trace A (trace.lineEquiv.symm line) original
    (by simpa only [Equiv.apply_symm_apply] using missing)
  simpa only [Equiv.apply_symm_apply] using deleted

/-- The same actual exceptional lines give a concrete original-bottom
endpoint inventory with the same bound; no raw-link degree is used. -/
theorem q1217_actual_prefix_deleted_bottom_count {source target : MoleculeData}
    (trace : ODeletionPrefix source target) :
    ((q1217ActualPrefixDeletedLines trace).image
      trace.target_wellFormed.lineEndWellFormed.bottomEndOf).card ≤ 2 * trace.stepCount :=
  (Finset.card_image_le).trans (q1217_actual_prefix_deleted_lines_card trace)

end Boltzmann.HardSphere
