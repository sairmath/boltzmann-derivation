module

public import Boltzmann.HardSphere.ExactPenroseEquation510JoinedPairLocality
public import Boltzmann.HardSphere.ExactPenroseEquation510OrderLocality
public import Boltzmann.HardSphere.PartialDynamicsFunctionLocality

/-!
# Locality of the certified equation-(5.10) middle multiplier

The certified middle used in the current equation-(5.28) bridge is the
product of every multiplicity-free joined-pair interaction indicator and the
certified overlap-order indicator.  The joined-pair transport theorem proves
locality of each factor while preserving both reductions and the complete
Definition-5.3 interaction context.  The order transport theorem proves
locality while preserving the full associated topological reduction.

Their finite product therefore depends only on the ambient particle support
of the retained molecule.  This removes middle locality as an external field
from the equation-(5.28) bridge.  It does not prove that the full-reduction
order schedule is equivalent to the paper's literal `1_prec` predicate.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open scoped BigOperators NNReal

noncomputable section

/-- The finite product of all multiplicity-free joined-pair interaction
indicators depends only on the exact ambient particle support. -/
theorem definition57ExactEquation510JoinedPairProduct_dependsOnly_ambient
    {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule)
    (M : Definition57OneLayerMolecule ell)
    (boundary : Definition57ExactEquation510CarrierBoundary N ell M) :
    Definition51FunctionDependsOnlyOn boundary.ambient.particleSet
      (fun z0 : Definition51FullConfiguration d N ↦
        ∏ pair : Definition57ExactJoinedClusterEdgePair M,
          definition57ExactJoinedPairInteractionIndicator
            truncated M boundary z0 pair) := by
  apply definition51FunctionDependsOnlyOn_fintypeProduct
  intro pair
  exact definition57ExactJoinedPairInteractionIndicator_dependsOnly_ambient
    truncated M boundary pair

/-- The complete boundary-certified middle multiplier depends only on the
ambient particle support of the one-layer molecule. -/
theorem definition57ExactEquation510MiddleMultiplier_dependsOnly_ambient
    {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule)
    (M : Definition57OneLayerMolecule ell)
    (boundary : Definition57ExactEquation510CarrierBoundary N ell M) :
    Definition51FunctionDependsOnlyOn boundary.ambient.particleSet
      (definition57ExactEquation510MiddleMultiplier
        truncated M boundary) := by
  unfold definition57ExactEquation510MiddleMultiplier
  apply definition51FunctionDependsOnlyOn_mul
  · exact
      definition57ExactEquation510JoinedPairProduct_dependsOnly_ambient
        truncated M boundary
  · exact
      definition57ExactCertifiedOverlapOrderIndicator_dependsOnly_particleSet
        truncated M boundary.ambient

end

end Boltzmann.HardSphere
