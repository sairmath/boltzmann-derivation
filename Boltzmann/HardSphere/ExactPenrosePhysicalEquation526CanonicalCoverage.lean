module

public import Boltzmann.HardSphere.ExactPenrosePhysicalEquation526CanonicalRestriction

/-!
# Canonical created-projection coverage for physical equation (5.26)

Every physical equation-(5.25) created class has a raw source presentation by
definition of the created carrier.  That source stores existence of an
overlap schedule and certified creation trace propositionally.  Choosing
those witnesses inside the proposition-valued surjectivity proof and using
the unconditional canonical complete-component restrictions produces an
explicit physical equation-(5.26) split boundary above the created class.

The exact numerical hypothesis `2 <= Lambda` remains necessary because it is
a field of the physical split boundary and is used by the retained regular/
error classification.  This file proves only created-projection coverage.  It
does not prove pair-projection coverage, equality of split fibers,
independence of different schedules or traces, or a global equation-(5.26)
bijection.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

/-- Every physical created class is the created projection of an explicit
canonical split boundary, assuming the exact classification premise
`2 <= Lambda`.

The source presentation, schedule, and trace chosen in this proof are not
asserted to be unique. -/
theorem definition510Equation526PhysicalSplitCreatedProjection_surjective_of_canonical
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    (two_le_Lambda : 2 ≤ parameters.Lambda) :
    Function.Surjective
      (definition510Equation526PhysicalSplitCreatedProjection
        (N := N) (ell := ell) (s := s)
        (parameters := parameters) (s_le_N := s_le_N)) := by
  intro createdClass
  rcases definition510Equation525PhysicalForgetClass_surjective createdClass with
    ⟨source, hsource⟩
  rcases source.2.2.2 with ⟨schedule, ⟨trace⟩⟩
  let boundary := definition510Equation526PhysicalCanonicalSplitBoundary
    source two_le_Lambda schedule trace
  refine ⟨boundary, ?_⟩
  change definition510Equation525PhysicalForgetClass source = createdClass
  exact hsource

/-- Equivalent left-total form of canonical created coverage: every created
class is related by the physical split relation to at least one printed pair
class.

No uniqueness of that pair class is claimed. -/
theorem definition510Equation526PhysicalSplitRelation_leftTotal_of_canonical
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    (two_le_Lambda : 2 ≤ parameters.Lambda)
    (createdClass : Definition510Equation525PhysicalCreatedClass
      N ell s parameters s_le_N) :
    ∃ pairClass : Definition510Equation526PhysicalPairClass
        N ell s parameters,
      Definition510Equation526PhysicalSplitRelation createdClass pairClass := by
  rcases
      definition510Equation526PhysicalSplitCreatedProjection_surjective_of_canonical
        (N := N) (ell := ell) (s := s) (parameters := parameters)
        (s_le_N := s_le_N) two_le_Lambda createdClass with
    ⟨boundary, hcreated⟩
  refine ⟨definition510Equation526PhysicalSplitPairProjection boundary, ?_⟩
  refine ⟨boundary, hcreated, rfl⟩

/-- The first clause of the equation-(5.26) split-span criterion is now
unconditional apart from its exact numerical classification premise.  The
other two clauses are intentionally not supplied here. -/
theorem definition510Equation526PhysicalSplitSpan_createdCoverage
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    (two_le_Lambda : 2 ≤ parameters.Lambda) :
    Function.Surjective
      (definition510Equation526PhysicalSplitCreatedProjection
        (N := N) (ell := ell) (s := s)
        (parameters := parameters) (s_le_N := s_le_N)) :=
  definition510Equation526PhysicalSplitCreatedProjection_surjective_of_canonical
    two_le_Lambda

end


end Boltzmann.HardSphere
