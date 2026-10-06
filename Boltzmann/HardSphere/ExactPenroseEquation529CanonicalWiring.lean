module

public import Boltzmann.HardSphere.ExactPenroseEquation510CanonicalCarrierBoundary
public import Boltzmann.HardSphere.ExactPenroseEquation529PermutedWiring
public import Boltzmann.HardSphere.ExactPenroseEquation529UniformFactorizedWiring
public import Boltzmann.HardSphere.ExactPenroseEquation529UnitFactorFamily

/-!
# The uniform equation-(5.10) chain at the canonical carrier boundaries

The uniform certified equation-(5.10) factor family, the factorized
equation-(5.29) realization, its truncated-indicator semantics, and
equation (5.15) are instantiated at the canonical per-molecule carrier
boundary family.  The per-molecule boundary inputs collapse to a choice
of all-O-deletion realization and the two ambient-label conditions per
molecule; everything below the boundary layer is proved.

The remaining named inputs of the equation-(5.15) endpoint at this
instantiation are exactly: the per-molecule deletion and label inputs,
the ambient coherence of the canonical family, the per-molecule
associated transport realizations with their flow-map conjugacy, and a
global `AL'(F)` factor family with its naturality.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open scoped NNReal

noncomputable section

variable {d N ell : ℕ} {epsilonT : ℝ} {tauT : ℝ≥0} {Lambda Gamma : ℕ}
  {rule : Definition51ModifiedEvolutionRule d N epsilonT}

/-- The uniform certified equation-(5.10) factor family at the canonical
carrier boundaries: only the per-molecule deletion and label inputs
remain. -/
def definition57ExactEquation510CanonicalTruncatedFactorFamily
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilonT tauT Lambda Gamma rule)
    (globalDeletion : ∀ M : Definition57OneLayerMolecule ell,
      AllODeletedCMolecule M.molecule.data)
    (labelBounds : ∀ (M : Definition57OneLayerMolecule ell)
      (line : M.molecule.data.incidence.Line),
      M.molecule.labels line ∈ Finset.Icc 1 N)
    (labelInjective : ∀ M : Definition57OneLayerMolecule ell,
      Function.Injective M.molecule.labels) :
    Definition510Equation529CarrierExactFactorFamily d ell :=
  definition57ExactEquation510UniformTruncatedFactorFamily truncated
    (definition57ExactCanonicalUniformCarrierBoundaryFamily_of_labels
      globalDeletion labelBounds labelInjective)

/-- The factorized equation-(5.29) realization whose truncated factors are
the canonical uniform equation-(5.10) family. -/
def definition510Equation529CanonicalFactorizedRealization
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilonT tauT Lambda Gamma rule)
    (globalDeletion : ∀ M : Definition57OneLayerMolecule ell,
      AllODeletedCMolecule M.molecule.data)
    (labelBounds : ∀ (M : Definition57OneLayerMolecule ell)
      (line : M.molecule.data.incidence.Line),
      M.molecule.labels line ∈ Finset.Icc 1 N)
    (labelInjective : ∀ M : Definition57OneLayerMolecule ell,
      Function.Injective M.molecule.labels)
    (epsilon : ℝ) (tau : PositiveLayerWidth)
    (associated : (M : Definition57OneLayerMolecule ell) →
      Definition57AssociatedTransportRealization d ell M epsilon tau)
    (allowedPrime : Definition510Equation529CarrierExactFactorFamily d ell) :
    Definition510Equation529CarrierExactFactorizedRealization
      d ell epsilon tau :=
  definition510Equation529FactorizedRealization_ofUniform truncated
    (definition57ExactCanonicalUniformCarrierBoundaryFamily_of_labels
      globalDeletion labelBounds labelInjective)
    epsilon tau associated allowedPrime

/-- Through each molecule's carrier chart, the canonical realization's
truncated multiplier is the certified equation-(5.10) indicator,
conditional only on the per-molecule deletion and label inputs. -/
theorem definition510Equation529CanonicalFactorizedRealization_truncatedIndicator
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilonT tauT Lambda Gamma rule)
    (globalDeletion : ∀ M : Definition57OneLayerMolecule ell,
      AllODeletedCMolecule M.molecule.data)
    (labelBounds : ∀ (M : Definition57OneLayerMolecule ell)
      (line : M.molecule.data.incidence.Line),
      M.molecule.labels line ∈ Finset.Icc 1 N)
    (labelInjective : ∀ M : Definition57OneLayerMolecule ell,
      Function.Injective M.molecule.labels)
    (epsilon : ℝ) (tau : PositiveLayerWidth)
    (associated : (M : Definition57OneLayerMolecule ell) →
      Definition57AssociatedTransportRealization d ell M epsilon tau)
    (allowedPrime : Definition510Equation529CarrierExactFactorFamily d ell)
    (M : Definition57OneLayerMolecule ell)
    (z0 : Definition51FullConfiguration d N) :
    (definition510Equation529CanonicalFactorizedRealization
        truncated globalDeletion labelBounds labelInjective epsilon tau
        associated allowedPrime).toPresentation.truncatedIndicator M
        (definition57ExactEquation510CarrierChart
          (definition57ExactCanonicalUniformCarrierBoundaryFamily_of_labels
            globalDeletion labelBounds labelInjective M)
          (definition51RestrictConfiguration
            (definition57ExactCanonicalUniformCarrierBoundaryFamily_of_labels
              globalDeletion labelBounds labelInjective
              M).ambient.particleSet z0)) =
      definition57ExactTruncatedMoleculeIndicator truncated M
        (definition57ExactCanonicalUniformCarrierBoundaryFamily_of_labels
          globalDeletion labelBounds labelInjective M) z0 :=
  definition510Equation529FactorizedRealization_ofUniform_truncatedIndicator
    truncated
    (definition57ExactCanonicalUniformCarrierBoundaryFamily_of_labels
      globalDeletion labelBounds labelInjective)
    epsilon tau associated allowedPrime M z0

/-- Equation (5.15) for the artificial Penrose operator assembled at the
canonical carrier boundaries, from ambient coherence of the canonical
family, flow-map conjugacy, and `AL'(F)` naturality. -/
theorem definition510Equation529Canonical_equation515
    {truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilonT tauT Lambda Gamma rule}
    {globalDeletion : ∀ M : Definition57OneLayerMolecule ell,
      AllODeletedCMolecule M.molecule.data}
    {labelBounds : ∀ (M : Definition57OneLayerMolecule ell)
      (line : M.molecule.data.incidence.Line),
      M.molecule.labels line ∈ Finset.Icc 1 N}
    {labelInjective : ∀ M : Definition57OneLayerMolecule ell,
      Function.Injective M.molecule.labels}
    {epsilon : ℝ} {tau : PositiveLayerWidth}
    {associated : (M : Definition57OneLayerMolecule ell) →
      Definition57AssociatedTransportRealization d ell M epsilon tau}
    {allowedPrime : Definition510Equation529CarrierExactFactorFamily d ell}
    (coherence : Definition57ExactEquation510AmbientCoherenceBoundary
      truncated
      (definition57ExactCanonicalUniformCarrierBoundaryFamily_of_labels
        globalDeletion labelBounds labelInjective))
    (flowMap_covariant : ∀
      (source target : Definition57OneLayerMolecule ell)
      (relabeling : Definition57OrderPreservingNonrootRelabeling
        source.molecule target.molecule)
      (targetZ : Boltzmann.Configuration d
        target.molecule.data.incidence.lineCount),
      definition57MoleculeDataIsoConfigurationEquiv (d := d)
          relabeling.dataIso
          ((associated target).flow.flowMap tau.1 targetZ) =
        (associated source).flow.flowMap tau.1
          (definition57MoleculeDataIsoConfigurationEquiv (d := d)
            relabeling.dataIso targetZ))
    (allowedPrime_natural :
      Definition510Equation529CarrierExactFactorNaturality allowedPrime) :
    Definition57Equation515CarrierExact d ell
      (definition510Equation529CanonicalFactorizedRealization
        truncated globalDeletion labelBounds labelInjective epsilon tau
        associated allowedPrime).toPresentation.artificialPenroseOperator :=
  definition510Equation529_equation515_ofAmbientCoherence
    coherence flowMap_covariant allowedPrime_natural

/-- Equation (5.15) for the artificial Penrose operator assembled at the
canonical carrier boundaries, from the permuted ambient coherence of the
canonical family — footnote 8's representation independence in its
satisfiable, permutation-conjugated form — together with flow-map
conjugacy and `AL'(F)` naturality. -/
theorem definition510Equation529Canonical_equation515_ofPermuted
    {truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilonT tauT Lambda Gamma rule}
    {globalDeletion : ∀ M : Definition57OneLayerMolecule ell,
      AllODeletedCMolecule M.molecule.data}
    {labelBounds : ∀ (M : Definition57OneLayerMolecule ell)
      (line : M.molecule.data.incidence.Line),
      M.molecule.labels line ∈ Finset.Icc 1 N}
    {labelInjective : ∀ M : Definition57OneLayerMolecule ell,
      Function.Injective M.molecule.labels}
    {epsilon : ℝ} {tau : PositiveLayerWidth}
    {associated : (M : Definition57OneLayerMolecule ell) →
      Definition57AssociatedTransportRealization d ell M epsilon tau}
    {allowedPrime : Definition510Equation529CarrierExactFactorFamily d ell}
    (coherence :
      Definition57ExactEquation510PermutedAmbientCoherenceBoundary
        truncated
        (definition57ExactCanonicalUniformCarrierBoundaryFamily_of_labels
          globalDeletion labelBounds labelInjective))
    (flowMap_covariant : ∀
      (source target : Definition57OneLayerMolecule ell)
      (relabeling : Definition57OrderPreservingNonrootRelabeling
        source.molecule target.molecule)
      (targetZ : Boltzmann.Configuration d
        target.molecule.data.incidence.lineCount),
      definition57MoleculeDataIsoConfigurationEquiv (d := d)
          relabeling.dataIso
          ((associated target).flow.flowMap tau.1 targetZ) =
        (associated source).flow.flowMap tau.1
          (definition57MoleculeDataIsoConfigurationEquiv (d := d)
            relabeling.dataIso targetZ))
    (allowedPrime_natural :
      Definition510Equation529CarrierExactFactorNaturality allowedPrime) :
    Definition57Equation515CarrierExact d ell
      (definition510Equation529CanonicalFactorizedRealization
        truncated globalDeletion labelBounds labelInjective epsilon tau
        associated allowedPrime).toPresentation.artificialPenroseOperator :=
  definition510Equation529_equation515_ofPermutedAmbientCoherence
    coherence flowMap_covariant allowedPrime_natural

/-- Equation (5.15) at the canonical boundaries with the unit
allowed-prime family — the regime of a selection with no residual
allowed pairs.  The named inputs reduce to the per-molecule deletion and
label inputs, the permuted ambient coherence, and the transport
realizations with their flow-map conjugacy. -/
theorem definition510Equation529Canonical_equation515_ofPermuted_unit
    {truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilonT tauT Lambda Gamma rule}
    {globalDeletion : ∀ M : Definition57OneLayerMolecule ell,
      AllODeletedCMolecule M.molecule.data}
    {labelBounds : ∀ (M : Definition57OneLayerMolecule ell)
      (line : M.molecule.data.incidence.Line),
      M.molecule.labels line ∈ Finset.Icc 1 N}
    {labelInjective : ∀ M : Definition57OneLayerMolecule ell,
      Function.Injective M.molecule.labels}
    {epsilon : ℝ} {tau : PositiveLayerWidth}
    {associated : (M : Definition57OneLayerMolecule ell) →
      Definition57AssociatedTransportRealization d ell M epsilon tau}
    (coherence :
      Definition57ExactEquation510PermutedAmbientCoherenceBoundary
        truncated
        (definition57ExactCanonicalUniformCarrierBoundaryFamily_of_labels
          globalDeletion labelBounds labelInjective))
    (flowMap_covariant : ∀
      (source target : Definition57OneLayerMolecule ell)
      (relabeling : Definition57OrderPreservingNonrootRelabeling
        source.molecule target.molecule)
      (targetZ : Boltzmann.Configuration d
        target.molecule.data.incidence.lineCount),
      definition57MoleculeDataIsoConfigurationEquiv (d := d)
          relabeling.dataIso
          ((associated target).flow.flowMap tau.1 targetZ) =
        (associated source).flow.flowMap tau.1
          (definition57MoleculeDataIsoConfigurationEquiv (d := d)
            relabeling.dataIso targetZ)) :
    Definition57Equation515CarrierExact d ell
      (definition510Equation529CanonicalFactorizedRealization
        truncated globalDeletion labelBounds labelInjective epsilon tau
        associated
        (definition510Equation529UnitFactorFamily d
          ell)).toPresentation.artificialPenroseOperator :=
  definition510Equation529Canonical_equation515_ofPermuted
    coherence flowMap_covariant
    (definition510Equation529UnitFactorFamily_natural d ell)

end

end Boltzmann.HardSphere
