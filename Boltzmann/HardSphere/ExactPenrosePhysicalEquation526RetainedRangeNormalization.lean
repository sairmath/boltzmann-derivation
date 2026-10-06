module

public import Boltzmann.HardSphere.ExactPenrosePhysicalEquation526BijectionBoundary
public import Boltzmann.HardSphere.ExactPenrosePhysicalEquation526RetainedNormalization
public import Boltzmann.Molecule.ODeletionIsoNormalization

/-!
# Necessary retained O-deletion domain of equation (5.26)

Every genuine physical equation-(5.26) split has a retained coordinate in
the exact local domain of complete O-deletion.  This property is invariant
under the strict physical pair relation, so it descends to printed-pair
classes and is necessary for membership in the split-pair projection range.

Consequently, surjectivity onto the current broad printed-pair carrier would
force every raw retained coordinate to have no fixed end incident to an
O-atom, equivalently to possess a complete O-deletion.  No converse range or
surjectivity statement is asserted: deletion-domain membership supplies no
bounded base, selection forest, chronological schedule, or creation ancestry.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

/-- Quotient-level necessary range predicate: the retained coordinate lies
in the exact local domain of complete O-deletion. -/
def Definition510Equation526PhysicalPairClassRetainedODeletionDomain
    {N ell s : ℕ} {parameters : Definition57Parameters}
    (pairClass : Definition510Equation526PhysicalPairClass
      N ell s parameters) : Prop :=
  Quotient.liftOn pairClass
    (fun pair ↦ NoFixedEndIncidentToOAtom pair.retained.1.data)
    (by
      intro first second equivalent
      rcases equivalent.1 with ⟨retainedIso⟩
      exact propext
        retainedIso.dataIso.noFixedEndIncidentToOAtom_iff.symm)

/-- Representative computation for the descended retained-deletion domain. -/
@[simp]
theorem
    definition510Equation526PhysicalPairClassRetainedODeletionDomain_mk
    {N ell s : ℕ} {parameters : Definition57Parameters}
    (pair : Definition510Equation526PhysicalPairRepresentative
      N ell s parameters) :
    Definition510Equation526PhysicalPairClassRetainedODeletionDomain
        (definition510Equation526PhysicalPairClass pair) ↔
      NoFixedEndIncidentToOAtom pair.retained.1.data :=
  Iff.rfl

/-- On a raw representative, the descended predicate is equivalently the
existence of a complete O-deletion of its retained coordinate. -/
theorem
    definition510Equation526PhysicalPairClassRetainedODeletionDomain_mk_iff_allODeletedCMolecule_nonempty
    {N ell s : ℕ} {parameters : Definition57Parameters}
    (pair : Definition510Equation526PhysicalPairRepresentative
      N ell s parameters) :
    Definition510Equation526PhysicalPairClassRetainedODeletionDomain
        (definition510Equation526PhysicalPairClass pair) ↔
      Nonempty (AllODeletedCMolecule pair.retained.1.data) := by
  rw [definition510Equation526PhysicalPairClassRetainedODeletionDomain_mk]
  exact (allODeletedCMolecule_nonempty_iff_noFixedEndIncidentToOAtom
    pair.retained.1.data pair.retained.1.wellFormed).symm

/-- Every explicit split-pair projection lies in the retained complete-
deletion domain. -/
theorem
    definition510Equation526PhysicalSplitPairProjection_retainedODeletionDomain
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    (split : Definition510Equation525526PhysicalSplitBoundary
      N ell s parameters s_le_N) :
    Definition510Equation526PhysicalPairClassRetainedODeletionDomain
      (definition510Equation526PhysicalSplitPairProjection split) := by
  change NoFixedEndIncidentToOAtom
    split.realization.retainedWithExternalRoots.data
  exact split.realization.retainedWithExternalRoots_noFixedEndIncidentToOAtom

/-- Membership in the split-pair projection range implies the descended
retained complete-deletion condition.  This is a one-way obstruction. -/
theorem
    definition510Equation526PhysicalPairClassRetainedODeletionDomain_of_mem_pairProjection_range
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    (pairClass : Definition510Equation526PhysicalPairClass
      N ell s parameters)
    (himage : pairClass ∈ Set.range
      (definition510Equation526PhysicalSplitPairProjection
        (N := N) (ell := ell) (s := s) (parameters := parameters)
        (s_le_N := s_le_N))) :
    Definition510Equation526PhysicalPairClassRetainedODeletionDomain
      pairClass := by
  rcases himage with ⟨split, rfl⟩
  exact
    definition510Equation526PhysicalSplitPairProjection_retainedODeletionDomain
      split

/-- Surjectivity onto the broad printed-pair carrier would force every raw
retained coordinate into the exact complete-deletion domain. -/
theorem
    definition510Equation526PhysicalPairRetainedODeletionDomain_of_pairProjection_surjective
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    (hsurjective : Function.Surjective
      (definition510Equation526PhysicalSplitPairProjection
        (N := N) (ell := ell) (s := s) (parameters := parameters)
        (s_le_N := s_le_N))) :
    ∀ pair : Definition510Equation526PhysicalPairRepresentative
        N ell s parameters,
      NoFixedEndIncidentToOAtom pair.retained.1.data ∧
        Nonempty (AllODeletedCMolecule pair.retained.1.data) := by
  intro pair
  have hclass :
      Definition510Equation526PhysicalPairClassRetainedODeletionDomain
        (definition510Equation526PhysicalPairClass pair) :=
    definition510Equation526PhysicalPairClassRetainedODeletionDomain_of_mem_pairProjection_range
      (definition510Equation526PhysicalPairClass pair)
      (hsurjective (definition510Equation526PhysicalPairClass pair))
  have noFixed : NoFixedEndIncidentToOAtom pair.retained.1.data :=
    definition510Equation526PhysicalPairClassRetainedODeletionDomain_mk pair
      |>.mp hclass
  exact ⟨noFixed,
    (allODeletedCMolecule_nonempty_iff_noFixedEndIncidentToOAtom
      pair.retained.1.data pair.retained.1.wellFormed).mpr noFixed⟩

end

end Boltzmann.HardSphere
