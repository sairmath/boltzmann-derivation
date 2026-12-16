module

public import Boltzmann.HardSphere.ExactPenrosePhysicalEquation525SourceOperator
public import Boltzmann.HardSphere.ExactPenrosePhysicalEquation525ExtensionalReconstruction
public import Boltzmann.HardSphere.ExactPenrosePhysicalEquation525SourceCoherenceNaturality
public import Boltzmann.HardSphere.ExactPenrosePhysicalEquation525ExtensionalSums

/-!
# Full source-operator reindexing in equation (5.25)

Under naturality of the supplied realization family, the target-indexed
created-molecule core of the equation-(5.25) summand descends to created-target
classes.  The full summand also contains the concrete Definition-5.3
noninteraction multiplier over `AL(F)`, which is indexed by the source forest
and is not presently reconstructed directly from the raw created molecule.

This file isolates the exact missing whole-multiplier statement: concrete
`AL(F)` multiplier products attached to source presentations with physically
equivalent forgotten targets agree.  It proves this statement from the
existing source-level multiplier naturality and the explicit extensional
reconstruction criterion.  A created-target multiplier is then obtained by
choosing a source presentation in the already proved surjective forgetful
fiber.  Independence of that choice, created-target naturality, raw
full-operator compatibility, class compatibility, and pointwise `tsum`
reindexing are all derived.

No equality of complete operators occurs in a boundary structure.  At the
operator-factor level, the target-indexed created core is compared using its
proved sign identity and the concrete flow and indicator naturality fields;
the other input is equality of the complete `AL(F)` multiplier product.  No
transport of its individual overlap factors is claimed.

The final-O-atom criterion below is a sufficient geometric route to the
extensional reconstruction boundary.  Neither is inhabited in this file, but
the reconstruction boundary is not open:
`definition510Equation525PhysicalExtensionalBijectionBoundary_proved`
(`ExactPenrosePhysicalEquation525ProvedExtensionalBijection.lean`) supplies it
unconditionally, and it reaches the consumers through
`ExactPenrosePhysicalEquation517PaperRootSupport.lean`.  The chosen target
multiplier is still not claimed to be an intrinsic target-side construction
of `AL(F)`.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open scoped NNReal

noncomputable section

/-! ## A local geometric route to extensional reconstruction -/

/-- A sufficient final-O-atom reconstruction criterion.

For every physical equivalence of forgotten targets, it supplies compatible
physical isomorphisms of the targets and bases together with concrete creation
witnesses for which both ordered base-edge ancestry slots commute.  This is
strictly a geometric condition; it contains no operator or multiplier
equality. -/
def Definition510Equation525PhysicalFinalOAtomReconstructionCriterion
    (N ell s : ℕ) (parameters : Definition57Parameters)
    (s_le_N : s ≤ N) : Prop :=
  ∀ first second : Definition510Equation525PhysicalSourceRepresentative
      N ell s parameters s_le_N,
    PhysicalLabeledMoleculeEquivalent first.2.2.1 second.2.2.1 →
      ∃ baseIso : PhysicalLabeledMoleculeIso
          (definition510BaseLabeledMolecule
            (definition510Equation525PhysicalUnderlyingBase first.1))
          (definition510BaseLabeledMolecule
            (definition510Equation525PhysicalUnderlyingBase second.1)),
        ∃ targetIso : PhysicalLabeledMoleculeIso first.2.2.1 second.2.2.1,
          ∃ firstWitness : Definition510Equation525PhysicalCreationWitness
              first.1 s_le_N first.2.1 first.2.2.1,
            ∃ secondWitness : Definition510Equation525PhysicalCreationWitness
                second.1 s_le_N second.2.1 second.2.2.1,
              Definition510Equation525PhysicalFinalOAtomBaseEdgeNaturality
                baseIso targetIso firstWitness secondWitness

/-- Ordered final-O-atom ancestry reconstruction implies the exact
base-and-forest extensional reconstruction criterion. -/
theorem
    definition510Equation525PhysicalFinalOAtomReconstructionCriterion_implies_extensionalReconstruction
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    (criterion :
      Definition510Equation525PhysicalFinalOAtomReconstructionCriterion
        N ell s parameters s_le_N) :
    Definition510Equation525PhysicalExtensionalReconstructionCriterion
      N ell s parameters s_le_N := by
  intro first second targetsEquivalent
  rcases criterion first second targetsEquivalent with
    ⟨baseIso, targetIso, firstWitness, secondWitness, baseEdgeNaturality⟩
  refine ⟨baseIso, ?_⟩
  apply
    definition510Equation525Physical_canonicalForestCompatible_of_selectedOverlapBaseCompatible
  exact
    (definition510Equation525PhysicalSelectedOverlapBaseCompatible_iff_finalOAtomBaseEdgeNaturality).2
      baseEdgeNaturality

/-- The local final-O-atom criterion supplies the existing extensional
equation-(5.25) bijection boundary. -/
theorem
    Definition510Equation525PhysicalExtensionalBijectionBoundary.ofFinalOAtomReconstruction
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    (criterion :
      Definition510Equation525PhysicalFinalOAtomReconstructionCriterion
        N ell s parameters s_le_N) :
    Definition510Equation525PhysicalExtensionalBijectionBoundary
      N ell s parameters s_le_N :=
  .ofReconstruction
    (definition510Equation525PhysicalFinalOAtomReconstructionCriterion_implies_extensionalReconstruction
      criterion)

/-! ## The minimal `AL(F)` reconstruction law -/

/-- The concrete source-dependent `AL(F)` multiplier is determined by the
physical class of the forgotten created target.

This is the minimal factorization law needed below.  It compares only the
actual Definition-5.3 multipliers and does not postulate equality of the
created core or of the complete equation-(5.25) operators. -/
structure Definition510Equation525PhysicalAllowedMultiplierReconstruction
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
  multiplier_eq : ∀ first second,
    PhysicalLabeledMoleculeEquivalent
        (definition510Equation525PhysicalForget first).1
        (definition510Equation525PhysicalForget second).1 →
      definition510Equation525PhysicalSourceAllowedNoninteractionMultiplier
          truncated two_le_Lambda first (allowedBoundaries first) =
        definition510Equation525PhysicalSourceAllowedNoninteractionMultiplier
          truncated two_le_Lambda second (allowedBoundaries second)

namespace Definition510Equation525PhysicalAllowedMultiplierReconstruction

/-- Source-level `AL(F)` naturality factors through created targets once the
explicit base-and-forest reconstruction criterion is supplied. -/
theorem ofExtensionalReconstruction
    {d N ell s : ℕ} {epsilon : ℝ} {tau : ℝ≥0}
    {parameters : Definition57Parameters} {s_le_N : s ≤ N}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    {truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau parameters.Lambda parameters.Gamma rule}
    {two_le_Lambda : 2 ≤ parameters.Lambda}
    {createdRealizations :
      (target : Definition510Equation525PhysicalCreatedRepresentative
        N ell s parameters s_le_N) →
        Definition510Equation525PhysicalCreatedOperatorRealization
          d epsilon tau target}
    {allowedBoundaries :
      (source : Definition510Equation525PhysicalSourceRepresentative
        N ell s parameters s_le_N) →
        Definition510Equation525PhysicalSourceAllowedBoundary
          truncated source}
    (natural : Definition510Equation525PhysicalFullSourceDataNatural
      truncated two_le_Lambda createdRealizations allowedBoundaries)
    (reconstruction :
      Definition510Equation525PhysicalExtensionalReconstructionCriterion
        N ell s parameters s_le_N) :
    Definition510Equation525PhysicalAllowedMultiplierReconstruction
      truncated two_le_Lambda allowedBoundaries where
  multiplier_eq first second targetsEquivalent :=
    natural.allowedMultiplier_eq first second
      ((definition510Equation525PhysicalExtensionalRawUniquenessCriterion_of_reconstruction
        reconstruction) first second targetsEquivalent)

/-- An extensional bijection boundary exposes exactly enough reconstruction
to make the source-dependent multiplier target-determined. -/
theorem ofBoundary
    {d N ell s : ℕ} {epsilon : ℝ} {tau : ℝ≥0}
    {parameters : Definition57Parameters} {s_le_N : s ≤ N}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    {truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau parameters.Lambda parameters.Gamma rule}
    {two_le_Lambda : 2 ≤ parameters.Lambda}
    {createdRealizations :
      (target : Definition510Equation525PhysicalCreatedRepresentative
        N ell s parameters s_le_N) →
        Definition510Equation525PhysicalCreatedOperatorRealization
          d epsilon tau target}
    {allowedBoundaries :
      (source : Definition510Equation525PhysicalSourceRepresentative
        N ell s parameters s_le_N) →
        Definition510Equation525PhysicalSourceAllowedBoundary
          truncated source}
    (natural : Definition510Equation525PhysicalFullSourceDataNatural
      truncated two_le_Lambda createdRealizations allowedBoundaries)
    (boundary : Definition510Equation525PhysicalExtensionalBijectionBoundary
      N ell s parameters s_le_N) :
    Definition510Equation525PhysicalAllowedMultiplierReconstruction
      truncated two_le_Lambda allowedBoundaries :=
  .ofExtensionalReconstruction natural boundary.reconstruction

/-- The ordered final-O-atom geometric criterion is a sufficient local input
for target-determination of the concrete `AL(F)` multiplier. -/
theorem ofFinalOAtomReconstruction
    {d N ell s : ℕ} {epsilon : ℝ} {tau : ℝ≥0}
    {parameters : Definition57Parameters} {s_le_N : s ≤ N}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    {truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau parameters.Lambda parameters.Gamma rule}
    {two_le_Lambda : 2 ≤ parameters.Lambda}
    {createdRealizations :
      (target : Definition510Equation525PhysicalCreatedRepresentative
        N ell s parameters s_le_N) →
        Definition510Equation525PhysicalCreatedOperatorRealization
          d epsilon tau target}
    {allowedBoundaries :
      (source : Definition510Equation525PhysicalSourceRepresentative
        N ell s parameters s_le_N) →
        Definition510Equation525PhysicalSourceAllowedBoundary
          truncated source}
    (natural : Definition510Equation525PhysicalFullSourceDataNatural
      truncated two_le_Lambda createdRealizations allowedBoundaries)
    (criterion :
      Definition510Equation525PhysicalFinalOAtomReconstructionCriterion
        N ell s parameters s_le_N) :
    Definition510Equation525PhysicalAllowedMultiplierReconstruction
      truncated two_le_Lambda allowedBoundaries :=
  .ofExtensionalReconstruction natural
    (definition510Equation525PhysicalFinalOAtomReconstructionCriterion_implies_extensionalReconstruction
      criterion)

end Definition510Equation525PhysicalAllowedMultiplierReconstruction

/-! ## Reconstructing the multiplier on raw created targets -/

/-- Choose one source presentation in the proved-surjective forgetful fiber of
a raw created target.  All mathematical independence properties used below
are proved from `AllowedMultiplierReconstruction`. -/
def definition510Equation525PhysicalChosenSourceOfCreated
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    (target : Definition510Equation525PhysicalCreatedRepresentative
      N ell s parameters s_le_N) :
    Definition510Equation525PhysicalSourceRepresentative
      N ell s parameters s_le_N :=
  Classical.choose
    (definition510Equation525PhysicalForget_surjective target)

@[simp]
theorem definition510Equation525PhysicalForget_chosenSourceOfCreated
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    (target : Definition510Equation525PhysicalCreatedRepresentative
      N ell s parameters s_le_N) :
    definition510Equation525PhysicalForget
        (definition510Equation525PhysicalChosenSourceOfCreated target) =
      target :=
  Classical.choose_spec
    (definition510Equation525PhysicalForget_surjective target)

/-- A raw created-target `AL(F)` multiplier reconstructed from one source in
its forgetful fiber.  Its choice independence is proved below; it is not
claimed to be an intrinsic formula on the created molecule. -/
def definition510Equation525PhysicalReconstructedCreatedAllowedMultiplier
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
          truncated source)
    (target : Definition510Equation525PhysicalCreatedRepresentative
      N ell s parameters s_le_N) :
    Definition57Function (Definition51FullConfiguration d N) :=
  definition510Equation525PhysicalSourceAllowedNoninteractionMultiplier
    truncated two_le_Lambda
      (definition510Equation525PhysicalChosenSourceOfCreated target)
      (allowedBoundaries
        (definition510Equation525PhysicalChosenSourceOfCreated target))

/-- The reconstructed raw target multiplier is invariant under physical
created-target isomorphism. -/
theorem
    definition510Equation525PhysicalReconstructedCreatedAllowedMultiplier_invariant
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
          truncated source)
    (reconstruction :
      Definition510Equation525PhysicalAllowedMultiplierReconstruction
        truncated two_le_Lambda allowedBoundaries)
    (first second : Definition510Equation525PhysicalCreatedRepresentative
      N ell s parameters s_le_N)
    (equivalent : PhysicalLabeledMoleculeEquivalent first.1 second.1) :
    definition510Equation525PhysicalReconstructedCreatedAllowedMultiplier
        truncated two_le_Lambda allowedBoundaries first =
      definition510Equation525PhysicalReconstructedCreatedAllowedMultiplier
        truncated two_le_Lambda allowedBoundaries second := by
  apply reconstruction.multiplier_eq
  simpa using equivalent

/-- On every displayed source presentation, the reconstructed target
multiplier is exactly the original concrete `AL(F)` multiplier. -/
theorem
    definition510Equation525PhysicalSourceAllowedMultiplier_eq_reconstructedCreated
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
          truncated source)
    (reconstruction :
      Definition510Equation525PhysicalAllowedMultiplierReconstruction
        truncated two_le_Lambda allowedBoundaries)
    (source : Definition510Equation525PhysicalSourceRepresentative
      N ell s parameters s_le_N) :
    definition510Equation525PhysicalSourceAllowedNoninteractionMultiplier
        truncated two_le_Lambda source (allowedBoundaries source) =
      definition510Equation525PhysicalReconstructedCreatedAllowedMultiplier
        truncated two_le_Lambda allowedBoundaries
          (definition510Equation525PhysicalForget source) := by
  apply reconstruction.multiplier_eq
  rw [definition510Equation525PhysicalForget_chosenSourceOfCreated]
  exact ⟨PhysicalLabeledMoleculeIso.refl _⟩

/-- Every source in the literal forgetful fiber computes the same reconstructed
created-target multiplier.  This is the explicit choice-independence law. -/
theorem
    definition510Equation525PhysicalSourceAllowedMultiplier_eq_reconstructedCreated_of_forget_eq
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
          truncated source)
    (reconstruction :
      Definition510Equation525PhysicalAllowedMultiplierReconstruction
        truncated two_le_Lambda allowedBoundaries)
    (source : Definition510Equation525PhysicalSourceRepresentative
      N ell s parameters s_le_N)
    (target : Definition510Equation525PhysicalCreatedRepresentative
      N ell s parameters s_le_N)
    (forget_eq : definition510Equation525PhysicalForget source = target) :
    definition510Equation525PhysicalSourceAllowedNoninteractionMultiplier
        truncated two_le_Lambda source (allowedBoundaries source) =
      definition510Equation525PhysicalReconstructedCreatedAllowedMultiplier
        truncated two_le_Lambda allowedBoundaries target := by
  subst target
  exact
    definition510Equation525PhysicalSourceAllowedMultiplier_eq_reconstructedCreated
      truncated two_le_Lambda allowedBoundaries reconstruction source

/-! ## The reconstructed full created-target operator -/

/-- The full created-target operator obtained by composing the existing
target-indexed core for the supplied realization family with the separately
reconstructed complete `AL(F)` multiplier. -/
def definition510Equation525PhysicalReconstructedFullCreatedOperator
    {d N ell s : ℕ} {epsilon : ℝ} {tau : ℝ≥0}
    {parameters : Definition57Parameters} {s_le_N : s ≤ N}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau parameters.Lambda parameters.Gamma rule)
    (two_le_Lambda : 2 ≤ parameters.Lambda)
    (createdRealizations :
      (target : Definition510Equation525PhysicalCreatedRepresentative
        N ell s parameters s_le_N) →
        Definition510Equation525PhysicalCreatedOperatorRealization
          d epsilon tau target)
    (allowedBoundaries :
      (source : Definition510Equation525PhysicalSourceRepresentative
        N ell s parameters s_le_N) →
        Definition510Equation525PhysicalSourceAllowedBoundary
          truncated source)
    (target : Definition510Equation525PhysicalCreatedRepresentative
      N ell s parameters s_le_N) :
    Definition57LinearOperator (Definition51FullConfiguration d N) :=
  (definition510Equation525PhysicalCreatedOperator
      truncated createdRealizations target).comp
    (definition57MultiplicationOperator
      (definition510Equation525PhysicalReconstructedCreatedAllowedMultiplier
        truncated two_le_Lambda allowedBoundaries target))

/-- Factorwise naturality implies invariance of the reconstructed full
created-target operator. -/
theorem
    definition510Equation525PhysicalReconstructedFullCreatedOperator_invariant
    {d N ell s : ℕ} {epsilon : ℝ} {tau : ℝ≥0}
    {parameters : Definition57Parameters} {s_le_N : s ≤ N}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau parameters.Lambda parameters.Gamma rule)
    (two_le_Lambda : 2 ≤ parameters.Lambda)
    (createdRealizations :
      (target : Definition510Equation525PhysicalCreatedRepresentative
        N ell s parameters s_le_N) →
        Definition510Equation525PhysicalCreatedOperatorRealization
          d epsilon tau target)
    (allowedBoundaries :
      (source : Definition510Equation525PhysicalSourceRepresentative
        N ell s parameters s_le_N) →
        Definition510Equation525PhysicalSourceAllowedBoundary
          truncated source)
    (createdNatural :
      Definition510Equation525PhysicalCreatedOperatorRealizationsNatural
        truncated createdRealizations)
    (reconstruction :
      Definition510Equation525PhysicalAllowedMultiplierReconstruction
        truncated two_le_Lambda allowedBoundaries) :
    Definition510Equation525PhysicalCreatedOperatorInvariant
      (definition510Equation525PhysicalReconstructedFullCreatedOperator
        truncated two_le_Lambda createdRealizations allowedBoundaries) := by
  intro first second equivalent
  have core_eq :=
    definition510Equation525PhysicalCreatedOperator_invariant_of_natural
      truncated createdRealizations createdNatural first second equivalent
  have multiplier_eq :=
    definition510Equation525PhysicalReconstructedCreatedAllowedMultiplier_invariant
      truncated two_le_Lambda allowedBoundaries reconstruction
        first second equivalent
  unfold definition510Equation525PhysicalReconstructedFullCreatedOperator
  rw [core_eq, multiplier_eq]

/-- The complete source operator agrees with the reconstructed created-target
operator after separately comparing its core and whole-multiplier inputs. -/
theorem
    definition510Equation525PhysicalFullSourceOperator_rawCompatible_reconstructed
    {d N ell s : ℕ} {epsilon : ℝ} {tau : ℝ≥0}
    {parameters : Definition57Parameters} {s_le_N : s ≤ N}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau parameters.Lambda parameters.Gamma rule)
    (two_le_Lambda : 2 ≤ parameters.Lambda)
    (createdRealizations :
      (target : Definition510Equation525PhysicalCreatedRepresentative
        N ell s parameters s_le_N) →
        Definition510Equation525PhysicalCreatedOperatorRealization
          d epsilon tau target)
    (allowedBoundaries :
      (source : Definition510Equation525PhysicalSourceRepresentative
        N ell s parameters s_le_N) →
        Definition510Equation525PhysicalSourceAllowedBoundary
          truncated source)
    (reconstruction :
      Definition510Equation525PhysicalAllowedMultiplierReconstruction
        truncated two_le_Lambda allowedBoundaries) :
    Definition510Equation525PhysicalRawOperatorCompatibility
      (definition510Equation525PhysicalFullSourceOperator truncated
        two_le_Lambda createdRealizations allowedBoundaries)
      (definition510Equation525PhysicalReconstructedFullCreatedOperator
        truncated two_le_Lambda createdRealizations allowedBoundaries) := by
  intro source
  unfold definition510Equation525PhysicalFullSourceOperator
  unfold definition510Equation525PhysicalReconstructedFullCreatedOperator
  rw [definition510Equation525PhysicalCreatedCoreSourceOperator_rawCompatible]
  rw [definition510Equation525PhysicalSourceAllowedMultiplier_eq_reconstructedCreated
    truncated two_le_Lambda allowedBoundaries reconstruction source]

/-! ## Class compatibility and exact `tsum` transport -/

/-- Descend the reconstructed full created-target operator to strict physical
created classes.  Its proof uses target-indexed core naturality and naturality
of the complete `AL(F)` multiplier product. -/
def definition510Equation525PhysicalReconstructedFullCreatedClassOperator
    {d N ell s : ℕ} {epsilon : ℝ} {tau : ℝ≥0}
    {parameters : Definition57Parameters} {s_le_N : s ≤ N}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau parameters.Lambda parameters.Gamma rule)
    (two_le_Lambda : 2 ≤ parameters.Lambda)
    (createdRealizations :
      (target : Definition510Equation525PhysicalCreatedRepresentative
        N ell s parameters s_le_N) →
        Definition510Equation525PhysicalCreatedOperatorRealization
          d epsilon tau target)
    (allowedBoundaries :
      (source : Definition510Equation525PhysicalSourceRepresentative
        N ell s parameters s_le_N) →
        Definition510Equation525PhysicalSourceAllowedBoundary
          truncated source)
    (createdNatural :
      Definition510Equation525PhysicalCreatedOperatorRealizationsNatural
        truncated createdRealizations)
    (reconstruction :
      Definition510Equation525PhysicalAllowedMultiplierReconstruction
        truncated two_le_Lambda allowedBoundaries) :
    Definition510Equation525PhysicalCreatedClass
        N ell s parameters s_le_N →
      Definition57LinearOperator (Definition51FullConfiguration d N) :=
  definition510Equation525PhysicalCreatedClassOperator
    (definition510Equation525PhysicalReconstructedFullCreatedOperator
      truncated two_le_Lambda createdRealizations allowedBoundaries)
    (definition510Equation525PhysicalReconstructedFullCreatedOperator_invariant
      truncated two_le_Lambda createdRealizations allowedBoundaries
        createdNatural reconstruction)

@[simp]
theorem
    definition510Equation525PhysicalReconstructedFullCreatedClassOperator_mk
    {d N ell s : ℕ} {epsilon : ℝ} {tau : ℝ≥0}
    {parameters : Definition57Parameters} {s_le_N : s ≤ N}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau parameters.Lambda parameters.Gamma rule)
    (two_le_Lambda : 2 ≤ parameters.Lambda)
    (createdRealizations :
      (target : Definition510Equation525PhysicalCreatedRepresentative
        N ell s parameters s_le_N) →
        Definition510Equation525PhysicalCreatedOperatorRealization
          d epsilon tau target)
    (allowedBoundaries :
      (source : Definition510Equation525PhysicalSourceRepresentative
        N ell s parameters s_le_N) →
        Definition510Equation525PhysicalSourceAllowedBoundary
          truncated source)
    (createdNatural :
      Definition510Equation525PhysicalCreatedOperatorRealizationsNatural
        truncated createdRealizations)
    (reconstruction :
      Definition510Equation525PhysicalAllowedMultiplierReconstruction
        truncated two_le_Lambda allowedBoundaries)
    (target : Definition510Equation525PhysicalCreatedRepresentative
      N ell s parameters s_le_N) :
    definition510Equation525PhysicalReconstructedFullCreatedClassOperator
        truncated two_le_Lambda createdRealizations allowedBoundaries
          createdNatural reconstruction
          (definition510Equation525PhysicalCreatedClass target) =
      definition510Equation525PhysicalReconstructedFullCreatedOperator
        truncated two_le_Lambda createdRealizations allowedBoundaries target :=
  rfl

/-- Exact class-level compatibility for the complete equation-(5.25)
summand.  The core and `AL(F)` factors are proved compatible separately. -/
theorem
    definition510Equation525PhysicalFullExtensionalClassOperator_compatible_reconstructed
    {d N ell s : ℕ} {epsilon : ℝ} {tau : ℝ≥0}
    {parameters : Definition57Parameters} {s_le_N : s ≤ N}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau parameters.Lambda parameters.Gamma rule)
    (two_le_Lambda : 2 ≤ parameters.Lambda)
    (createdRealizations :
      (target : Definition510Equation525PhysicalCreatedRepresentative
        N ell s parameters s_le_N) →
        Definition510Equation525PhysicalCreatedOperatorRealization
          d epsilon tau target)
    (allowedBoundaries :
      (source : Definition510Equation525PhysicalSourceRepresentative
        N ell s parameters s_le_N) →
        Definition510Equation525PhysicalSourceAllowedBoundary
          truncated source)
    (natural : Definition510Equation525PhysicalFullSourceDataNatural
      truncated two_le_Lambda createdRealizations allowedBoundaries)
    (reconstruction :
      Definition510Equation525PhysicalAllowedMultiplierReconstruction
        truncated two_le_Lambda allowedBoundaries) :
    Definition510Equation525PhysicalExtensionalClassOperatorCompatibility
      (definition510Equation525PhysicalFullExtensionalSourceClassOperator
        truncated two_le_Lambda createdRealizations allowedBoundaries natural)
      (definition510Equation525PhysicalReconstructedFullCreatedClassOperator
        truncated two_le_Lambda createdRealizations allowedBoundaries
          natural.createdNatural reconstruction) :=
  definition510Equation525PhysicalExtensionalClassOperator_compatible
    (definition510Equation525PhysicalFullSourceOperator truncated
      two_le_Lambda createdRealizations allowedBoundaries)
    (definition510Equation525PhysicalReconstructedFullCreatedOperator
      truncated two_le_Lambda createdRealizations allowedBoundaries)
    (definition510Equation525PhysicalFullSourceOperator_extensionalInvariant
      truncated two_le_Lambda createdRealizations allowedBoundaries natural)
    (definition510Equation525PhysicalReconstructedFullCreatedOperator_invariant
      truncated two_le_Lambda createdRealizations allowedBoundaries
        natural.createdNatural reconstruction)
    (definition510Equation525PhysicalFullSourceOperator_rawCompatible_reconstructed
      truncated two_le_Lambda createdRealizations allowedBoundaries
        reconstruction)

/-- A supplied extensional bijection boundary and structural naturality give
class compatibility for the full summand without any operator-equality field. -/
theorem
    definition510Equation525PhysicalFullExtensionalClassOperator_compatible_of_boundary
    {d N ell s : ℕ} {epsilon : ℝ} {tau : ℝ≥0}
    {parameters : Definition57Parameters} {s_le_N : s ≤ N}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau parameters.Lambda parameters.Gamma rule)
    (two_le_Lambda : 2 ≤ parameters.Lambda)
    (createdRealizations :
      (target : Definition510Equation525PhysicalCreatedRepresentative
        N ell s parameters s_le_N) →
        Definition510Equation525PhysicalCreatedOperatorRealization
          d epsilon tau target)
    (allowedBoundaries :
      (source : Definition510Equation525PhysicalSourceRepresentative
        N ell s parameters s_le_N) →
        Definition510Equation525PhysicalSourceAllowedBoundary
          truncated source)
    (natural : Definition510Equation525PhysicalFullSourceDataNatural
      truncated two_le_Lambda createdRealizations allowedBoundaries)
    (boundary : Definition510Equation525PhysicalExtensionalBijectionBoundary
      N ell s parameters s_le_N) :
    Definition510Equation525PhysicalExtensionalClassOperatorCompatibility
      (definition510Equation525PhysicalFullExtensionalSourceClassOperator
        truncated two_le_Lambda createdRealizations allowedBoundaries natural)
      (definition510Equation525PhysicalReconstructedFullCreatedClassOperator
        truncated two_le_Lambda createdRealizations allowedBoundaries
          natural.createdNatural
          (.ofBoundary natural boundary)) :=
  definition510Equation525PhysicalFullExtensionalClassOperator_compatible_reconstructed
    truncated two_le_Lambda createdRealizations allowedBoundaries natural
      (.ofBoundary natural boundary)

/-- Pointwise signed summability and exact `tsum` reindexing for the complete
equation-(5.25) operator family. -/
theorem
    definition510Equation525PhysicalFullExtensional_summable_and_tsum_eq
    {d N ell s : ℕ} {epsilon : ℝ} {tau : ℝ≥0}
    {parameters : Definition57Parameters} {s_le_N : s ≤ N}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau parameters.Lambda parameters.Gamma rule)
    (two_le_Lambda : 2 ≤ parameters.Lambda)
    (createdRealizations :
      (target : Definition510Equation525PhysicalCreatedRepresentative
        N ell s parameters s_le_N) →
        Definition510Equation525PhysicalCreatedOperatorRealization
          d epsilon tau target)
    (allowedBoundaries :
      (source : Definition510Equation525PhysicalSourceRepresentative
        N ell s parameters s_le_N) →
        Definition510Equation525PhysicalSourceAllowedBoundary
          truncated source)
    (natural : Definition510Equation525PhysicalFullSourceDataNatural
      truncated two_le_Lambda createdRealizations allowedBoundaries)
    (boundary : Definition510Equation525PhysicalExtensionalBijectionBoundary
      N ell s parameters s_le_N)
    (f : Definition57Function (Definition51FullConfiguration d N))
    (output : Definition51FullConfiguration d N)
    (sourceSummable : Summable (fun sourceClass ↦
      definition510Equation525PhysicalFullExtensionalSourceClassOperator
        truncated two_le_Lambda createdRealizations allowedBoundaries natural
          sourceClass f output)) :
    Summable (fun createdClass ↦
        definition510Equation525PhysicalReconstructedFullCreatedClassOperator
          truncated two_le_Lambda createdRealizations allowedBoundaries
            natural.createdNatural (.ofBoundary natural boundary)
            createdClass f output) ∧
      (∑' sourceClass,
          definition510Equation525PhysicalFullExtensionalSourceClassOperator
            truncated two_le_Lambda createdRealizations allowedBoundaries
              natural sourceClass f output) =
        ∑' createdClass,
          definition510Equation525PhysicalReconstructedFullCreatedClassOperator
            truncated two_le_Lambda createdRealizations allowedBoundaries
              natural.createdNatural (.ofBoundary natural boundary)
              createdClass f output := by
  apply definition510Equation525PhysicalExtensional_summable_and_tsum_eq
    boundary
  · intro sourceClass
    exact congrArg
      (fun operator : Definition57LinearOperator
          (Definition51FullConfiguration d N) ↦ operator f output)
      (definition510Equation525PhysicalFullExtensionalClassOperator_compatible_of_boundary
        truncated two_le_Lambda createdRealizations allowedBoundaries natural
          boundary sourceClass)
  · exact sourceSummable

/-- Pointwise summability of the reconstructed created-class family follows
from pointwise summability of the complete extensional source family. -/
theorem
    definition510Equation525PhysicalReconstructedFullCreated_pointwiseSummable
    {d N ell s : ℕ} {epsilon : ℝ} {tau : ℝ≥0}
    {parameters : Definition57Parameters} {s_le_N : s ≤ N}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau parameters.Lambda parameters.Gamma rule)
    (two_le_Lambda : 2 ≤ parameters.Lambda)
    (createdRealizations :
      (target : Definition510Equation525PhysicalCreatedRepresentative
        N ell s parameters s_le_N) →
        Definition510Equation525PhysicalCreatedOperatorRealization
          d epsilon tau target)
    (allowedBoundaries :
      (source : Definition510Equation525PhysicalSourceRepresentative
        N ell s parameters s_le_N) →
        Definition510Equation525PhysicalSourceAllowedBoundary
          truncated source)
    (natural : Definition510Equation525PhysicalFullSourceDataNatural
      truncated two_le_Lambda createdRealizations allowedBoundaries)
    (boundary : Definition510Equation525PhysicalExtensionalBijectionBoundary
      N ell s parameters s_le_N)
    (sourceSummable : Definition57PointwiseSummableLinearOperatorFamily
      (definition510Equation525PhysicalFullExtensionalSourceClassOperator
        truncated two_le_Lambda createdRealizations allowedBoundaries natural)) :
    Definition57PointwiseSummableLinearOperatorFamily
      (definition510Equation525PhysicalReconstructedFullCreatedClassOperator
        truncated two_le_Lambda createdRealizations allowedBoundaries
          natural.createdNatural (.ofBoundary natural boundary)) := by
  intro f output
  exact
    (definition510Equation525PhysicalFullExtensional_summable_and_tsum_eq
      truncated two_le_Lambda createdRealizations allowedBoundaries natural
        boundary f output (sourceSummable f output)).1

/-- Equality of the complete source-class and reconstructed created-class
operator series for equation (5.25). -/
theorem
    definition510Equation525PhysicalFullExtensional_reindexedOperatorSeries
    {d N ell s : ℕ} {epsilon : ℝ} {tau : ℝ≥0}
    {parameters : Definition57Parameters} {s_le_N : s ≤ N}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau parameters.Lambda parameters.Gamma rule)
    (two_le_Lambda : 2 ≤ parameters.Lambda)
    (createdRealizations :
      (target : Definition510Equation525PhysicalCreatedRepresentative
        N ell s parameters s_le_N) →
        Definition510Equation525PhysicalCreatedOperatorRealization
          d epsilon tau target)
    (allowedBoundaries :
      (source : Definition510Equation525PhysicalSourceRepresentative
        N ell s parameters s_le_N) →
        Definition510Equation525PhysicalSourceAllowedBoundary
          truncated source)
    (natural : Definition510Equation525PhysicalFullSourceDataNatural
      truncated two_le_Lambda createdRealizations allowedBoundaries)
    (boundary : Definition510Equation525PhysicalExtensionalBijectionBoundary
      N ell s parameters s_le_N)
    (sourceSummable : Definition57PointwiseSummableLinearOperatorFamily
      (definition510Equation525PhysicalFullExtensionalSourceClassOperator
        truncated two_le_Lambda createdRealizations allowedBoundaries natural)) :
    definition57LinearOperatorSeries
        (definition510Equation525PhysicalFullExtensionalSourceClassOperator
          truncated two_le_Lambda createdRealizations allowedBoundaries natural)
        sourceSummable =
      definition57LinearOperatorSeries
        (definition510Equation525PhysicalReconstructedFullCreatedClassOperator
          truncated two_le_Lambda createdRealizations allowedBoundaries
            natural.createdNatural (.ofBoundary natural boundary))
        (definition510Equation525PhysicalReconstructedFullCreated_pointwiseSummable
          truncated two_le_Lambda createdRealizations allowedBoundaries natural
            boundary sourceSummable) := by
  apply LinearMap.ext
  intro f
  funext output
  exact
    (definition510Equation525PhysicalFullExtensional_summable_and_tsum_eq
      truncated two_le_Lambda createdRealizations allowedBoundaries natural
        boundary f output (sourceSummable f output)).2

end

end Boltzmann.HardSphere
