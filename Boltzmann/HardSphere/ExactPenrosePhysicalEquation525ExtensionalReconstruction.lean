module

public import Boltzmann.HardSphere.ExactPenrosePhysicalEquation525SourceCoherence

/-!
# The exact extensional reconstruction criterion in equation (5.25)

The paper-facing source relation has no schedule or trace coordinates.  After
the canonical possible-overlap construction, reconstruction from a created
target has exactly one remaining form: find a physical isomorphism of the two
base C-molecules whose induced overlap equivalence maps the first selected
forest onto the second.

This file packages that literal reconstruction condition and proves that it is
equivalent to raw uniqueness, quotient injectivity, and the existing
proposition-valued bijection boundary.  It does not construct an inhabitant.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

/-- Exact structural reconstruction required by the printed equation-(5.25)
index.  Target physical equivalence supplies a target isomorphism, and the
conclusion asks precisely for existence of a compatible base isomorphism. -/
def Definition510Equation525PhysicalExtensionalReconstructionCriterion
    (N ell s : ℕ) (parameters : Definition57Parameters)
    (s_le_N : s ≤ N) : Prop :=
  ∀ first second : Definition510Equation525PhysicalSourceRepresentative
      N ell s parameters s_le_N,
    PhysicalLabeledMoleculeEquivalent
        (definition510Equation525PhysicalForget first).1
        (definition510Equation525PhysicalForget second).1 →
      ∃ baseIso : PhysicalLabeledMoleculeIso
          (definition510BaseLabeledMolecule
            (definition510Equation525PhysicalUnderlyingBase first.1))
          (definition510BaseLabeledMolecule
            (definition510Equation525PhysicalUnderlyingBase second.1)),
        Definition510Equation525PhysicalCanonicalForestCompatible baseIso

/-- Paper-facing raw uniqueness implies the exact base-and-forest
reconstruction criterion. -/
theorem
    definition510Equation525PhysicalExtensionalRawUniquenessCriterion_implies_reconstruction
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    (criterion :
      Definition510Equation525PhysicalExtensionalRawUniquenessCriterion
        N ell s parameters s_le_N) :
    Definition510Equation525PhysicalExtensionalReconstructionCriterion
      N ell s parameters s_le_N := by
  intro first second targetsEquivalent
  have sourceEquivalent := criterion first second targetsEquivalent
  rcases
      (definition510Equation525PhysicalExtensionalSourceEquivalent_iff_exists_canonicalForestCompatible
        first second).mp sourceEquivalent with
    ⟨baseIso, _targetIso, forestCompatible⟩
  exact ⟨baseIso, forestCompatible⟩

/-- The exact base-and-forest reconstruction criterion recovers paper-facing
raw uniqueness. -/
theorem
    definition510Equation525PhysicalExtensionalRawUniquenessCriterion_of_reconstruction
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    (criterion :
      Definition510Equation525PhysicalExtensionalReconstructionCriterion
        N ell s parameters s_le_N) :
    Definition510Equation525PhysicalExtensionalRawUniquenessCriterion
      N ell s parameters s_le_N := by
  intro first second targetsEquivalent
  rcases targetsEquivalent with ⟨targetIso⟩
  rcases criterion first second ⟨targetIso⟩ with
    ⟨baseIso, forestCompatible⟩
  apply
    (definition510Equation525PhysicalExtensionalSourceEquivalent_iff_exists_canonicalForestCompatible
      first second).mpr
  exact ⟨baseIso, targetIso, forestCompatible⟩

/-- The structural reconstruction criterion is exactly the paper-facing raw
uniqueness statement. -/
theorem
    definition510Equation525PhysicalExtensionalReconstructionCriterion_iff_rawUniqueness
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N} :
    Definition510Equation525PhysicalExtensionalReconstructionCriterion
        N ell s parameters s_le_N ↔
      Definition510Equation525PhysicalExtensionalRawUniquenessCriterion
        N ell s parameters s_le_N :=
  ⟨definition510Equation525PhysicalExtensionalRawUniquenessCriterion_of_reconstruction,
    definition510Equation525PhysicalExtensionalRawUniquenessCriterion_implies_reconstruction⟩

/-- The same structural condition is exactly injectivity of the extensional
source-to-created forgetful map. -/
theorem
    definition510Equation525PhysicalExtensionalReconstructionCriterion_iff_injective
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N} :
    Definition510Equation525PhysicalExtensionalReconstructionCriterion
        N ell s parameters s_le_N ↔
      Function.Injective
        (definition510Equation525PhysicalForgetExtensionalSourceClass
          (N := N) (ell := ell) (s := s)
          (parameters := parameters) (s_le_N := s_le_N)) := by
  rw [definition510Equation525PhysicalExtensionalReconstructionCriterion_iff_rawUniqueness,
    definition510Equation525PhysicalExtensionalRawUniquenessCriterion_iff_injective]

/-- Construct the existing conditional equation-(5.25) bijection boundary
from the exact structural reconstruction condition. -/
theorem Definition510Equation525PhysicalExtensionalBijectionBoundary.ofReconstruction
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    (criterion :
      Definition510Equation525PhysicalExtensionalReconstructionCriterion
        N ell s parameters s_le_N) :
    Definition510Equation525PhysicalExtensionalBijectionBoundary
      N ell s parameters s_le_N :=
  .ofRawUniquenessCriterion
    (definition510Equation525PhysicalExtensionalRawUniquenessCriterion_of_reconstruction
      criterion)

/-- Every existing bijection boundary exposes the exact structural
reconstruction criterion. -/
theorem Definition510Equation525PhysicalExtensionalBijectionBoundary.reconstruction
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    (boundary : Definition510Equation525PhysicalExtensionalBijectionBoundary
      N ell s parameters s_le_N) :
    Definition510Equation525PhysicalExtensionalReconstructionCriterion
      N ell s parameters s_le_N :=
  definition510Equation525PhysicalExtensionalRawUniquenessCriterion_implies_reconstruction
    boundary.rawUniquenessCriterion

end

end Boltzmann.HardSphere
