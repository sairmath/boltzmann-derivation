module

public import Boltzmann.HardSphere.ClusterExpansion

/-!
# Lemma 5.6 at the strength the paper's proof actually gives

`Lemma56SourceClaim` asks for `Lemma56FullToComponentPartialFlowClaim`, the
pointwise factorization of the truncated full flow into the component partial
product.  The library's own docstring on the almost-everywhere form records that
the paper's proof parts establish that weaker form, and that the pointwise claim
is strictly stronger.  So equation (5.7) is currently derived from a premise
stronger than its source.

This file supplies the paper-strength statement alongside the existing one, and
marks exactly where the strengthening is needed.

What the weaker premise does give.  Combined with the pointwise
partial-to-molecule bridge, the almost-everywhere factorization yields the flow
identity of equation (5.7) almost everywhere.  That is `lemma56_equation57_ae`
below, and it is the first conjunct of `lemma56_equation57` at paper strength.

What it does not give, and the reason is structural rather than a gap in this
file.  The second conjunct of equation (5.7) is an identity of fiber-sum
operators, and `definition55FlowOperator` reads the flow map on the preimage of
each point.  Preimages of a fiber sum are null sets in general, so an
almost-everywhere statement about the map says nothing about its values there.
No amount of work on the measure-theoretic side converts the almost-everywhere
factorization into the operator identity; that conjunct genuinely needs the
pointwise claim.  This is why the existing source claim is stated as it is, and
the observation is recorded in the assumption ledger rather than left implicit.

Nothing here weakens or replaces `lemma56_equation57`, which is unchanged.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open MeasureTheory
open scoped ENNReal NNReal

set_option autoImplicit false

noncomputable section

/-- The Lemma-5.6 source data at the strength the paper's proof establishes:
the factorization is required only almost everywhere. -/
structure Lemma56AESourceClaim
    {d N ell k : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule)
    {IsComponent : Definition55ComponentRealizationPredicate N ell}
    (ambient : Definition55FullOneLayerCMolecule N ell)
    (family : Definition55IndexedComponentFamily (k := k)
      IsComponent ambient)
    {IsPrescribed : Definition56ComponentPrescriptionPredicates
      (d := d) (epsilon := epsilon) family}
    (prescribed :
      Definition56MoleculePrescribedDynamicsFamily family IsPrescribed) :
    Prop where
  /-- The Lemma-5.6 reduction equivalence, unchanged. -/
  ae_reduction_iff_conditions :
    Lemma56AEEquivalenceClaim truncated ambient family
  /-- The factorization, required only almost everywhere. -/
  full_to_component_partial_ae :
    Lemma56FullToComponentPartialFlowClaimAE truncated family
  /-- The partial-to-molecule bridge, unchanged. -/
  partial_to_molecule :
    Definition56PartialToMoleculeFlowBridge truncated family prescribed

/-- The pointwise source claim implies the paper-strength one.

This is a weakening of one field and nothing else; the other two are carried
through verbatim. -/
theorem Lemma56AESourceClaim.of_pointwise
    {d N ell k : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    {truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule}
    {IsComponent : Definition55ComponentRealizationPredicate N ell}
    {ambient : Definition55FullOneLayerCMolecule N ell}
    {family : Definition55IndexedComponentFamily (k := k)
      IsComponent ambient}
    {IsPrescribed : Definition56ComponentPrescriptionPredicates
      (d := d) (epsilon := epsilon) family}
    {prescribed :
      Definition56MoleculePrescribedDynamicsFamily family IsPrescribed}
    (claim : Lemma56SourceClaim truncated ambient family prescribed) :
    Lemma56AESourceClaim truncated ambient family prescribed where
  ae_reduction_iff_conditions := claim.ae_reduction_iff_conditions
  full_to_component_partial_ae :=
    lemma56FullToComponentPartialFlowClaimAE_of_pointwise
      claim.full_to_component_partial
  partial_to_molecule := claim.partial_to_molecule

/-- Equation (5.7)'s flow identity, almost everywhere, from the paper-strength
source data.

Only the flow identity is claimed.  The operator identity of the full
equation (5.7) is not derivable from these hypotheses, because a fiber-sum
operator reads the flow map on preimages, which are null. -/
theorem lemma56_equation57_ae
    {d N ell k : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    {truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule}
    {IsComponent : Definition55ComponentRealizationPredicate N ell}
    {ambient : Definition55FullOneLayerCMolecule N ell}
    {family : Definition55IndexedComponentFamily (k := k)
      IsComponent ambient}
    {IsPrescribed : Definition56ComponentPrescriptionPredicates
      (d := d) (epsilon := epsilon) family}
    {prescribed :
      Definition56MoleculePrescribedDynamicsFamily family IsPrescribed}
    (claim : Lemma56AESourceClaim truncated ambient family prescribed)
    (time : ℝ≥0) (htime : time ∈ Set.Icc 0 tau) :
    ∀ᵐ z0 : Definition51FullConfiguration d N ∂volume,
      z0 ∈ definition56InitialSet truncated family →
        definition56TruncatedFullFlowMap truncated time z0 =
          definition56MoleculeProductFlowMap prescribed time z0 := by
  filter_upwards [claim.full_to_component_partial_ae] with z0 factorization
  intro hz0
  exact (factorization hz0 time htime).trans
    (definition56_componentPartialProduct_eq_moleculeProduct
      claim.partial_to_molecule z0 hz0 time htime)

end

end Boltzmann.HardSphere
