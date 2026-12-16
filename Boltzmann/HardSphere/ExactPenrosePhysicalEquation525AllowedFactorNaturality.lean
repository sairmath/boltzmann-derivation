module

public import Boltzmann.HardSphere.ExactPenrosePhysicalEquation525FullSourceReindexing

/-!
# Factorwise naturality of the equation-(5.25) `AL(F)` multiplier

The complete source summand in equation (5.25) contains a finite product of
Definition-5.3 noninteraction factors indexed by the literal Penrose allowed
set `AL(F)`.  The existing full-source interface asks directly for equality
of this complete product under an extensional source isomorphism.

This file replaces that whole-product obligation by two strictly local
geometric laws.  The possible-overlap equivalence must preserve membership
in the two allowed sets, and every allowed Definition-5.3 factor must agree
after that equivalence.  A finite-product reindexing then proves equality of
the complete multipliers and supplies the existing full-source naturality
interface.

Neither local law is constructed here.  In particular, preservation of the
Penrose forbidden set and naturality of the component-restriction interaction
contexts remain explicit.  No created-target reconstruction, equation-(5.25)
bijection, or global operator-series identity is asserted without the
separate hypotheses already required by the imported modules.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open scoped BigOperators NNReal

noncomputable section

/-! ## Local allowed-set and factor laws -/

/-- Factorwise naturality data for the concrete source-dependent `AL(F)`
multiplier.

The first field is the exact membership law for the finite allowed set.  The
second compares only factors which actually occur in that set.  Both laws are
stated for a supplied paper-facing extensional source isomorphism, so no
choice of a witness from the source-equivalence proposition is hidden in the
boundary. -/
structure Definition510Equation525PhysicalAllowedFactorNaturality
    {d N ell s : ℕ} {epsilon : ℝ} {tau : ℝ≥0}
    {parameters : Definition57Parameters} {s_le_N : s ≤ N}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau parameters.Lambda parameters.Gamma rule)
    (two_le_Lambda : 2 ≤ parameters.Lambda)
    (allowedBoundaries :
      (source : Definition510Equation525PhysicalSourceRepresentative
        N ell s parameters s_le_N) →
        Definition510Equation525PhysicalSourceAllowedBoundary
          truncated source) : Prop where
  /-- The source isomorphism carries precisely the first Penrose allowed set
  to the second one. -/
  allowed_mem_iff : ∀
      (first second : Definition510Equation525PhysicalSourceRepresentative
        N ell s parameters s_le_N)
      (iso : Definition510Equation525PhysicalExtensionalSourcePresentationIso
        first second)
      (overlap : Definition510PossibleOverlap
        (definition510Equation525PhysicalUnderlyingBase first.1)),
    overlap ∈ definition510PenroseAllowedSet
        (definition510Equation525PhysicalUnderlyingBase first.1)
        s_le_N parameters.Lambda two_le_Lambda first.2.1 ↔
      iso.overlapEquiv overlap ∈ definition510PenroseAllowedSet
        (definition510Equation525PhysicalUnderlyingBase second.1)
        s_le_N parameters.Lambda two_le_Lambda second.2.1
  /-- Every factor which occurs in the first allowed set equals its transported
  factor in the second source presentation, on the same literal physical
  configuration. -/
  factor_eq : ∀
      (first second : Definition510Equation525PhysicalSourceRepresentative
        N ell s parameters s_le_N)
      (iso : Definition510Equation525PhysicalExtensionalSourcePresentationIso
        first second)
      (overlap : Definition510PossibleOverlap
        (definition510Equation525PhysicalUnderlyingBase first.1)),
    overlap ∈ definition510PenroseAllowedSet
        (definition510Equation525PhysicalUnderlyingBase first.1)
        s_le_N parameters.Lambda two_le_Lambda first.2.1 →
      ∀ z0 : Definition51FullConfiguration d N,
        (allowedBoundaries first).interaction.noninteractionFactor overlap z0 =
          (allowedBoundaries second).interaction.noninteractionFactor
            (iso.overlapEquiv overlap) z0

namespace Definition510Equation525PhysicalAllowedFactorNaturality

variable {d N ell s : ℕ} {epsilon : ℝ} {tau : ℝ≥0}
  {parameters : Definition57Parameters} {s_le_N : s ≤ N}
  {rule : Definition51ModifiedEvolutionRule d N epsilon}
  {truncated : Definition53TruncatedPartialDynamicsRealization
    d N epsilon tau parameters.Lambda parameters.Gamma rule}
  {two_le_Lambda : 2 ≤ parameters.Lambda}
  {allowedBoundaries :
    (source : Definition510Equation525PhysicalSourceRepresentative
      N ell s parameters s_le_N) →
      Definition510Equation525PhysicalSourceAllowedBoundary truncated source}

/-- The local membership law gives literal equality between the mapped first
allowed set and the second allowed set. -/
theorem allowedSet_map
    (natural : Definition510Equation525PhysicalAllowedFactorNaturality
      truncated two_le_Lambda allowedBoundaries)
    {first second : Definition510Equation525PhysicalSourceRepresentative
      N ell s parameters s_le_N}
    (iso : Definition510Equation525PhysicalExtensionalSourcePresentationIso
      first second) :
    Finset.map iso.overlapEquiv.toEmbedding
        (definition510PenroseAllowedSet
          (definition510Equation525PhysicalUnderlyingBase first.1)
          s_le_N parameters.Lambda two_le_Lambda first.2.1) =
      definition510PenroseAllowedSet
        (definition510Equation525PhysicalUnderlyingBase second.1)
        s_le_N parameters.Lambda two_le_Lambda second.2.1 := by
  classical
  ext secondOverlap
  constructor
  · intro mapped
    rcases Finset.mem_map.mp mapped with
      ⟨firstOverlap, firstMem, mapped_eq⟩
    rw [← mapped_eq]
    exact (natural.allowed_mem_iff first second iso firstOverlap).mp firstMem
  · intro secondMem
    let firstOverlap := iso.overlapEquiv.symm secondOverlap
    apply Finset.mem_map.mpr
    refine ⟨firstOverlap, ?_, iso.overlapEquiv.apply_symm_apply secondOverlap⟩
    apply (natural.allowed_mem_iff first second iso firstOverlap).mpr
    simpa [firstOverlap] using secondMem

/-- Reindexing the finite product and applying the factor law proves equality
of the complete concrete `AL(F)` multipliers. -/
theorem multiplier_eq_of_presentationIso
    (natural : Definition510Equation525PhysicalAllowedFactorNaturality
      truncated two_le_Lambda allowedBoundaries)
    {first second : Definition510Equation525PhysicalSourceRepresentative
      N ell s parameters s_le_N}
    (iso : Definition510Equation525PhysicalExtensionalSourcePresentationIso
      first second) :
    definition510Equation525PhysicalSourceAllowedNoninteractionMultiplier
        truncated two_le_Lambda first (allowedBoundaries first) =
      definition510Equation525PhysicalSourceAllowedNoninteractionMultiplier
        truncated two_le_Lambda second (allowedBoundaries second) := by
  classical
  funext z0
  change
    (∏ overlap ∈ definition510PenroseAllowedSet
        (definition510Equation525PhysicalUnderlyingBase first.1)
        s_le_N parameters.Lambda two_le_Lambda first.2.1,
      (allowedBoundaries first).interaction.noninteractionFactor overlap z0) =
      ∏ overlap ∈ definition510PenroseAllowedSet
        (definition510Equation525PhysicalUnderlyingBase second.1)
        s_le_N parameters.Lambda two_le_Lambda second.2.1,
      (allowedBoundaries second).interaction.noninteractionFactor overlap z0
  calc
    (∏ overlap ∈ definition510PenroseAllowedSet
        (definition510Equation525PhysicalUnderlyingBase first.1)
        s_le_N parameters.Lambda two_le_Lambda first.2.1,
      (allowedBoundaries first).interaction.noninteractionFactor overlap z0) =
        ∏ overlap ∈ definition510PenroseAllowedSet
          (definition510Equation525PhysicalUnderlyingBase first.1)
          s_le_N parameters.Lambda two_le_Lambda first.2.1,
          (allowedBoundaries second).interaction.noninteractionFactor
            (iso.overlapEquiv overlap) z0 := by
      apply Finset.prod_congr rfl
      intro overlap overlapMem
      exact natural.factor_eq first second iso overlap overlapMem z0
    _ = ∏ overlap ∈ Finset.map iso.overlapEquiv.toEmbedding
          (definition510PenroseAllowedSet
            (definition510Equation525PhysicalUnderlyingBase first.1)
            s_le_N parameters.Lambda two_le_Lambda first.2.1),
          (allowedBoundaries second).interaction.noninteractionFactor
            overlap z0 := by
      symm
      exact Finset.prod_map _ iso.overlapEquiv.toEmbedding _
    _ = ∏ overlap ∈ definition510PenroseAllowedSet
          (definition510Equation525PhysicalUnderlyingBase second.1)
          s_le_N parameters.Lambda two_le_Lambda second.2.1,
          (allowedBoundaries second).interaction.noninteractionFactor
            overlap z0 := by
      rw [natural.allowedSet_map iso]

/-- Factorwise naturality plus the existing created-core naturality supplies
the full structural naturality interface for equation-(5.25) source
summands. -/
theorem toFullSourceDataNatural
    (natural : Definition510Equation525PhysicalAllowedFactorNaturality
      truncated two_le_Lambda allowedBoundaries)
    {createdRealizations :
      (target : Definition510Equation525PhysicalCreatedRepresentative
        N ell s parameters s_le_N) →
        Definition510Equation525PhysicalCreatedOperatorRealization
          d epsilon tau target}
    (createdNatural :
      Definition510Equation525PhysicalCreatedOperatorRealizationsNatural
        truncated createdRealizations) :
    Definition510Equation525PhysicalFullSourceDataNatural
      truncated two_le_Lambda createdRealizations allowedBoundaries where
  createdNatural := createdNatural
  allowedMultiplier_eq first second equivalent := by
    rcases equivalent with ⟨iso⟩
    exact natural.multiplier_eq_of_presentationIso iso

/-- Consequently the complete source operator is extensionally invariant
once the created core and the individual `AL(F)` factors are natural. -/
theorem fullSourceOperator_extensionalInvariant
    (natural : Definition510Equation525PhysicalAllowedFactorNaturality
      truncated two_le_Lambda allowedBoundaries)
    {createdRealizations :
      (target : Definition510Equation525PhysicalCreatedRepresentative
        N ell s parameters s_le_N) →
        Definition510Equation525PhysicalCreatedOperatorRealization
          d epsilon tau target}
    (createdNatural :
      Definition510Equation525PhysicalCreatedOperatorRealizationsNatural
        truncated createdRealizations) :
    Definition510Equation525PhysicalExtensionalSourceOperatorInvariant
      (definition510Equation525PhysicalFullSourceOperator truncated
        two_le_Lambda createdRealizations allowedBoundaries) :=
  definition510Equation525PhysicalFullSourceOperator_extensionalInvariant
    truncated two_le_Lambda createdRealizations allowedBoundaries
      (natural.toFullSourceDataNatural createdNatural)

/-- Under the separate extensional reconstruction criterion, the local
factor laws also prove that the complete multiplier is determined by the
forgotten created target. -/
theorem toAllowedMultiplierReconstruction
    (natural : Definition510Equation525PhysicalAllowedFactorNaturality
      truncated two_le_Lambda allowedBoundaries)
    (reconstruction :
      Definition510Equation525PhysicalExtensionalReconstructionCriterion
        N ell s parameters s_le_N) :
    Definition510Equation525PhysicalAllowedMultiplierReconstruction
      truncated two_le_Lambda allowedBoundaries where
  multiplier_eq first second targetsEquivalent := by
    have sourceEquivalent :=
      (definition510Equation525PhysicalExtensionalRawUniquenessCriterion_of_reconstruction
        reconstruction) first second targetsEquivalent
    rcases sourceEquivalent with ⟨iso⟩
    exact natural.multiplier_eq_of_presentationIso iso

end Definition510Equation525PhysicalAllowedFactorNaturality

end

end Boltzmann.HardSphere
