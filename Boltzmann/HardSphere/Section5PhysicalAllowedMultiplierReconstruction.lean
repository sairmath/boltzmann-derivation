module

public import Boltzmann.HardSphere.Section5PhysicalInteractionFactorNaturality
public import Boltzmann.HardSphere.ExactPenrosePhysicalEquation525ProvedExtensionalBijection

/-!
# Actual target reconstruction of the physical AL multiplier

Source: the reindexing in (5.25) and the subsequent construction (5.29),
arXiv:2408.07818v3, pp.45--47. The complete original product of actual
Definition-5.3 factors is independent of the physically equivalent source
presentation which creates the target. Both inputs of the old interface
are now proved: full source reconstruction and local factor naturality.
This does not assert naturality or existence of the created-core flow.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere
open Boltzmann.Molecule
noncomputable section

variable {d N ell s : ℕ} {epsilon : ℝ} {tau : NNReal}
  {parameters : Definition57Parameters} {s_le_N : s ≤ N}
  {rule : Definition51ModifiedEvolutionRule d N epsilon}
  (truncated : Definition53TruncatedPartialDynamicsRealization
    d N epsilon tau parameters.Lambda parameters.Gamma rule)
  (two : 2 ≤ parameters.Lambda)
  (boundaries : (source : Definition510Equation525PhysicalSourceRepresentative
    N ell s parameters s_le_N) → Definition510Equation525PhysicalSourceAllowedBoundary truncated source)

/-- The old target-multiplier reconstruction boundary is inhabited from
actual geometry, with no factor/product/target-invariance premise. -/
theorem section5Equation525PhysicalAllowedMultiplierReconstruction_proved :
    Definition510Equation525PhysicalAllowedMultiplierReconstruction truncated two boundaries :=
  (section5Equation525PhysicalAllowedFactorNaturality_proved truncated two boundaries
    ).toAllowedMultiplierReconstruction
      definition510Equation525PhysicalExtensionalReconstructionCriterion_proved

/-- The literal source-dependent AL products are equal for any two
physically equivalent created targets. The boundary presentations may be
chosen independently; their complete component witnesses are compared. -/
theorem section5Equation525AllowedMultiplier_eq_of_createdEquivalent
    (first second : Definition510Equation525PhysicalSourceRepresentative N ell s parameters s_le_N)
    (equivalent : PhysicalLabeledMoleculeEquivalent
      (definition510Equation525PhysicalForget first).1
      (definition510Equation525PhysicalForget second).1) :
    definition510Equation525PhysicalSourceAllowedNoninteractionMultiplier
        truncated two first (boundaries first) =
      definition510Equation525PhysicalSourceAllowedNoninteractionMultiplier
        truncated two second (boundaries second) :=
  (section5Equation525PhysicalAllowedMultiplierReconstruction_proved truncated two boundaries
    ).multiplier_eq first second equivalent

/-- All allowed-product naturality is removed from the full source
boundary; ONLY the explicitly displayed actual created-core naturality
remains. This conditional result is not original (5.29) closure. -/
theorem section5Equation525FullSourceDataNatural_of_createdNatural
    (realizations : (target : Definition510Equation525PhysicalCreatedRepresentative
      N ell s parameters s_le_N) →
        Definition510Equation525PhysicalCreatedOperatorRealization d epsilon tau target)
    (createdNatural : Definition510Equation525PhysicalCreatedOperatorRealizationsNatural
      truncated realizations) :
    Definition510Equation525PhysicalFullSourceDataNatural truncated two realizations boundaries :=
  (section5Equation525PhysicalAllowedFactorNaturality_proved truncated two boundaries
    ).toFullSourceDataNatural createdNatural

end
end Boltzmann.HardSphere

