module

public import Boltzmann.HardSphere.ExactPenroseEquation529BoundedRetainedAllowedPrimeFactors
public import Boltzmann.HardSphere.Proposition512PhysicalConcreteRecurrenceCanonicalBoundedConstructors

/-!
# Common dynamics for bounded retained equation-(5.29) factors

The retained equation-(5.29) boundary stores its own modified rule, truncated
dynamics, carrier chart, and associated transport.  The canonical bounded
exact-sector construction stores corresponding outer choices.  Merely placing
the retained `AL'(F)` factors on the same normalized molecule carrier does not
identify those independently supplied choices.

This module exposes that identification without making it circular.  At an
active retained datum, common dynamics consists of equality of the modified
rule, equality of the truncated realization after dependent transport along
that rule equality, and equality of the associated transport operators after
transport along the datum's bounded-molecule equality.  Equality of full
associated realizations is not needed because equation (5.29) uses only their
transport operators.

Ambient-chart coherence is kept separate.  Equality of the two ambient
realizations is sufficient to recover the literal retained `AL'(F)` multiplier
through the outer equation-(5.10) chart; equality of the complete carrier
boundaries would unnecessarily identify their cluster-reconstruction choices.

Finally, a geometry-and-dynamics core omitting the abstract `allowedPrime`
field accepts the honest active-domain retained factor family and its
factorwise naturality.  The existing canonical construction then derives
equation (5.15); equation (5.15) is not an input.  Off the active domain the
factor multiplier remains the empty-product unit.  A separate predicate states
the additional semantic coverage needed on normalized exact-`F`
representatives.  No inhabitant of that predicate, no all-molecule coverage,
and no cross-sector equality is asserted.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

variable {d N ell Lambda Gamma : ℕ} {two_le_Lambda : 2 ≤ Lambda}
  {epsilon : ℝ} {tau : PositiveLayerWidth}

namespace Definition510Equation529BoundedRetainedAllowedPrimeDatum

variable {M : Definition57BoundedOneLayerMolecule N ell}

/-- Transport a retained datum's truncated realization to a specified outer
rule.  The explicit rule equality is needed because the rule occurs in the
realization's type. -/
def truncatedAtRule
    (datum : Definition510Equation529BoundedRetainedAllowedPrimeDatum
      d N ell Lambda Gamma two_le_Lambda epsilon tau M)
    (outerRule : Definition51ModifiedEvolutionRule d N epsilon)
    (rule_eq : datum.realization.rule = outerRule) :
    Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau.1 Lambda Gamma outerRule := by
  rw [← rule_eq]
  exact datum.realization.truncated

/-- Transport a retained datum's associated realization across its certified
equality with the bounded molecule carrying the total factor family. -/
def associatedAtBoundedMolecule
    (datum : Definition510Equation529BoundedRetainedAllowedPrimeDatum
      d N ell Lambda Gamma two_le_Lambda epsilon tau M) :
    Definition57AssociatedTransportRealization d ell M.1 epsilon tau := by
  rw [← datum.bounded_eq]
  exact datum.realization.associated

end Definition510Equation529BoundedRetainedAllowedPrimeDatum

/-- The weakest structural common-dynamics certificate used here for one
active retained datum and one outer fixed-`N` equation-(5.29) presentation.

The associated field identifies only the transport operators actually stored
by the presentation.  No covariance law and no assembled equation (5.15) is a
field of this structure. -/
structure Definition510Equation529ActiveRetainedCommonDynamics
    {M : Definition57BoundedOneLayerMolecule N ell}
    (datum : Definition510Equation529BoundedRetainedAllowedPrimeDatum
      d N ell Lambda Gamma two_le_Lambda epsilon tau M)
    (outerRule : Definition51ModifiedEvolutionRule d N epsilon)
    (outerTruncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau.1 Lambda Gamma outerRule)
    (outerAssociated : Definition57AssociatedTransportRealization
      d ell M.1 epsilon tau) where
  /-- The retained datum and outer presentation use the same modified rule. -/
  rule_eq : datum.realization.rule = outerRule
  /-- After transporting along `rule_eq`, both use the same truncated
  realization. -/
  truncated_eq : datum.truncatedAtRule outerRule rule_eq = outerTruncated
  /-- Both use the same associated transport operator on the bounded carrier. -/
  associatedTransport_eq :
    datum.associatedAtBoundedMolecule.transportOperator =
      outerAssociated.transportOperator

/-- The independent chart coherence needed to evaluate retained factors
through a particular outer equation-(5.10) carrier chart.

Only ambient realizations occur in the normalization chart.  Cluster and
joined-pair reconstruction data are deliberately not equated. -/
structure Definition510Equation529ActiveRetainedCarrierChartCoherence
    {M : Definition57BoundedOneLayerMolecule N ell}
    (datum : Definition510Equation529BoundedRetainedAllowedPrimeDatum
      d N ell Lambda Gamma two_le_Lambda epsilon tau M)
    (outerBoundary : Definition57ExactEquation510CarrierBoundary N ell M.1) where
  /-- The retained and outer carrier boundaries select the same ambient
  realization of the molecule labels. -/
  ambient_eq : datum.carrierBoundary.ambient = outerBoundary.ambient

/-- Through an ambient-coherent outer chart, the active total multiplier is
the literal ambient `AL'(F)` noninteraction product of the retained datum. -/
theorem definition510Equation529ActiveRetained_multiplier_chart_outer
    (family : Definition510Equation529BoundedRetainedAllowedPrimeDomain
      d N ell Lambda Gamma two_le_Lambda epsilon tau)
    (M : Definition57BoundedOneLayerMolecule N ell)
    (active : family.active M)
    (outerBoundary : Definition57ExactEquation510CarrierBoundary N ell M.1)
    (coherence : Definition510Equation529ActiveRetainedCarrierChartCoherence
      (family.retained M active) outerBoundary)
    (z0 : Definition51FullConfiguration d N) :
    family.factorFamily.multiplier M
        (definition57ExactEquation510CarrierChart outerBoundary
          (definition51RestrictConfiguration
            outerBoundary.ambient.particleSet z0)) =
      (family.retained M active).realization.allowedPrimeNoninteractionMultiplier
        z0 := by
  unfold definition57ExactEquation510CarrierChart
  rw [← coherence.ambient_eq]
  exact family.multiplier_chart_restrict_of_active M active z0

/-- Outside the explicitly supplied retained-data domain, the total retained
factor family contributes the neutral empty-product multiplier. -/
theorem definition510Equation529InactiveRetained_multiplier_eq_one
    (family : Definition510Equation529BoundedRetainedAllowedPrimeDomain
      d N ell Lambda Gamma two_le_Lambda epsilon tau)
    (M : Definition57BoundedOneLayerMolecule N ell)
    (inactive : ¬ family.active M)
    (z : Boltzmann.Configuration d
      M.1.molecule.data.incidence.lineCount) :
    family.factorFamily.multiplier M z = 1 :=
  family.multiplier_eq_one_of_not_active M inactive z

/-- The canonical bounded exact-sector inputs other than the abstract
candidate `allowedPrime` factor family and its naturality.

This core permits installing the retained-domain family directly, without
first constructing a dummy candidate family that will immediately be
discarded. -/
structure Definition510Equation529CanonicalBoundedExactSectorCore
    (d ell : ℕ) (epsilon : ℝ) (tau : PositiveLayerWidth)
    (Lambda Gamma : ℕ) where
  /-- The modified evolution rule in every exact particle-number sector. -/
  rule : (N : ℕ) → Definition51ModifiedEvolutionRule d N epsilon
  /-- The truncated dynamics in every exact particle-number sector. -/
  truncated : (N : ℕ) →
    Definition53TruncatedPartialDynamicsRealization d N epsilon tau.1
      Lambda Gamma (rule N)
  /-- One selected all-O deletion for every bounded molecule. -/
  globalDeletion : (N : ℕ) →
    (M : Definition57BoundedOneLayerMolecule N ell) →
      AllODeletedCMolecule M.1.molecule.data
  /-- The associated transport realization at every bounded molecule. -/
  associated : (N : ℕ) →
    (M : Definition57BoundedOneLayerMolecule N ell) →
      Definition57AssociatedTransportRealization d ell M.1 epsilon tau
  /-- Endpoint-local canonical docking for every bounded relabeling. -/
  dockingWitness : (N : ℕ) → ∀
    (source target : Definition57BoundedOneLayerMolecule N ell)
    (relabeling : Definition57BoundedOrderPreservingNonrootRelabeling
      source target),
    Definition57ExactCanonicalDockingWitnessAt
      (globalDeletion N source) (globalDeletion N target) relabeling
  /-- Relabel covariance of the selected truncated partial dynamics. -/
  hcovariant : (N : ℕ) → Definition51PartialDynamicsRelabelCovariance
    (truncated N).partialDynamics
  /-- Local governing-event equivariance in every sector. -/
  localGoverning : (N : ℕ) →
    Definition57ExactEquation510LocalGoverningEquivariance
      (ell := ell) (truncated N) (hcovariant N)
  /-- Conjugacy of the associated flow maps on bounded carriers. -/
  flowMap_covariant : ∀
    (N : ℕ)
    (source target : Definition57BoundedOneLayerMolecule N ell)
    (relabeling : Definition57BoundedOrderPreservingNonrootRelabeling
      source target)
    (targetZ : Boltzmann.Configuration d
      target.1.molecule.data.incidence.lineCount),
    definition57MoleculeDataIsoConfigurationEquiv (d := d)
        relabeling.dataIso
        ((associated N target).flow.flowMap tau.1 targetZ) =
      (associated N source).flow.flowMap tau.1
        (definition57MoleculeDataIsoConfigurationEquiv (d := d)
          relabeling.dataIso targetZ)

namespace Definition510Equation529CanonicalBoundedExactSectorCore

/-- Install the honest retained active-domain factors in the canonical bounded
exact-sector construction.

Factorwise naturality of the retained domain is the only allowed-prime
naturality input.  The canonical construction derives equation (5.15) after
this assembly. -/
def withRetainedAllowedPrime
    {d ell Lambda Gamma : ℕ} {two_le_Lambda : 2 ≤ Lambda}
    {epsilon : ℝ} {tau : PositiveLayerWidth}
    (core : Definition510Equation529CanonicalBoundedExactSectorCore
      d ell epsilon tau Lambda Gamma)
    (domain : (N : ℕ) →
      Definition510Equation529BoundedRetainedAllowedPrimeDomain
        d N ell Lambda Gamma two_le_Lambda epsilon tau)
    (natural : (N : ℕ) →
      Definition510Equation529BoundedRetainedAllowedPrimeDomainNaturality
        (domain N)) :
    Definition510Equation529CanonicalBoundedExactSectorFamily
      d ell epsilon tau Lambda Gamma where
  rule := core.rule
  truncated := core.truncated
  globalDeletion := core.globalDeletion
  associated := core.associated
  allowedPrime N := (domain N).factorFamily
  dockingWitness := core.dockingWitness
  hcovariant := core.hcovariant
  localGoverning := core.localGoverning
  flowMap_covariant := core.flowMap_covariant
  allowedPrime_natural N := (natural N).toFactorNaturality

/-- Installing the retained factor family gives bounded equation (5.15) in
every exact sector, as a conclusion of the existing canonical construction. -/
theorem withRetainedAllowedPrime_equation515
    {d ell Lambda Gamma : ℕ} {two_le_Lambda : 2 ≤ Lambda}
    {epsilon : ℝ} {tau : PositiveLayerWidth}
    (core : Definition510Equation529CanonicalBoundedExactSectorCore
      d ell epsilon tau Lambda Gamma)
    (domain : (N : ℕ) →
      Definition510Equation529BoundedRetainedAllowedPrimeDomain
        d N ell Lambda Gamma two_le_Lambda epsilon tau)
    (natural : (N : ℕ) →
      Definition510Equation529BoundedRetainedAllowedPrimeDomainNaturality
        (domain N))
    (N : ℕ) :
    Definition57BoundedEquation515CarrierExact d N ell
      ((core.withRetainedAllowedPrime domain natural).penrose N) :=
  (core.withRetainedAllowedPrime domain natural).equation515 N

/-- The same assembly supplies the normalized exact-`F` covariance consumed
by Proposition 5.12.  Active-domain coverage is not needed for this covariance
statement; it is a separate requirement for literal paper-factor semantics. -/
theorem withRetainedAllowedPrime_normalizedPhysicalEquation515
    {d ell Lambda Gamma : ℕ} {two_le_Lambda : 2 ≤ Lambda}
    {epsilon : ℝ} {tau : PositiveLayerWidth}
    (core : Definition510Equation529CanonicalBoundedExactSectorCore
      d ell epsilon tau Lambda Gamma)
    (domain : (N : ℕ) →
      Definition510Equation529BoundedRetainedAllowedPrimeDomain
        d N ell Lambda Gamma two_le_Lambda epsilon tau)
    (natural : (N : ℕ) →
      Definition510Equation529BoundedRetainedAllowedPrimeDomainNaturality
        (domain N))
    (parameters : Definition57Parameters) (s : ℕ) :
    Definition57ExactFNormalizedPhysicalEquation515 parameters s
      (definition57NIndexedBoundedPenroseExactSectorExtension
        (core.withRetainedAllowedPrime domain natural).penrose) :=
  (core.withRetainedAllowedPrime domain natural)
    |>.normalizedPhysicalEquation515 parameters s

end Definition510Equation529CanonicalBoundedExactSectorCore

/-- Sectorwise common-dynamics coherence for every active retained datum.

This certificate is semantic metadata for the retained realization.  The
factor-family adapter and its equation-(5.15) proof do not consume it. -/
structure Definition510Equation529CanonicalBoundedRetainedCommonDynamics
    {d ell Lambda Gamma : ℕ} {two_le_Lambda : 2 ≤ Lambda}
    {epsilon : ℝ} {tau : PositiveLayerWidth}
    (core : Definition510Equation529CanonicalBoundedExactSectorCore
      d ell epsilon tau Lambda Gamma)
    (domain : (N : ℕ) →
      Definition510Equation529BoundedRetainedAllowedPrimeDomain
        d N ell Lambda Gamma two_le_Lambda epsilon tau) where
  /-- Every supplied retained datum uses the outer sector's rule, truncated
  realization, and associated transport operator. -/
  active_coherence : ∀ (N : ℕ)
    (M : Definition57BoundedOneLayerMolecule N ell)
    (active : (domain N).active M),
    Definition510Equation529ActiveRetainedCommonDynamics
      ((domain N).retained M active)
      (core.rule N) (core.truncated N) (core.associated N M)

/-- Sectorwise ambient-chart coherence for every active retained datum.

This is separate from common dynamics because factor normalization uses only
the ambient realization, whereas the rule and transport choices do not
determine that chart. -/
structure Definition510Equation529CanonicalBoundedRetainedCarrierChartCoherence
    {d ell Lambda Gamma : ℕ} {two_le_Lambda : 2 ≤ Lambda}
    {epsilon : ℝ} {tau : PositiveLayerWidth}
    (core : Definition510Equation529CanonicalBoundedExactSectorCore
      d ell epsilon tau Lambda Gamma)
    (domain : (N : ℕ) →
      Definition510Equation529BoundedRetainedAllowedPrimeDomain
        d N ell Lambda Gamma two_le_Lambda epsilon tau) where
  /-- Every supplied datum selects the same ambient realization as the outer
  canonical equation-(5.10) boundary. -/
  active_coherence : ∀ (N : ℕ)
    (M : Definition57BoundedOneLayerMolecule N ell)
    (active : (domain N).active M),
    Definition510Equation529ActiveRetainedCarrierChartCoherence
      ((domain N).retained M active)
      (definition57ExactCanonicalBoundedUniformCarrierBoundaryFamily
        (core.globalDeletion N) M)

/-- The explicit additional coverage needed to know that every normalized
regular exact-`F` representative used at one root number lies in the retained
active domain of its exact particle-number sector.

The factor-family adapter does not prove or assume this proposition.  A weaker
operator-level replacement could instead show that the outer truncated term
vanishes on every inactive representative, but no such vanishing statement is
manufactured here. -/
def Definition510Equation529RetainedDomainCoversNormalizedExactF
    {d ell Lambda Gamma : ℕ} {two_le_Lambda : 2 ≤ Lambda}
    {epsilon : ℝ} {tau : PositiveLayerWidth}
    (domain : (N : ℕ) →
      Definition510Equation529BoundedRetainedAllowedPrimeDomain
        d N ell Lambda Gamma two_le_Lambda epsilon tau)
    (s : ℕ) : Prop :=
  ∀ (M : Definition57ExactF ⟨Lambda, Gamma⟩ ell s)
    (normalized : Remark513NormalizedLabelSet M.1),
    (domain M.1.data.incidence.particleLineNumber).active
      (definition57NormalizedExactFToExactBoundedSector
        ⟨Lambda, Gamma⟩ s M normalized)

end

end Boltzmann.HardSphere
