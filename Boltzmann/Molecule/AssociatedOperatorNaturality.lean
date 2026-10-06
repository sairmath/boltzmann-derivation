module

public import Boltzmann.Molecule.AssociatedSupportNaturality
public import Boltzmann.Molecule.AssociatedFlowFiberNaturality
public import Boltzmann.HardSphere.ExactPenroseEquation529CarrierExactNaturality

/-!
# Actual associated operators under trajectory conjugacy

Source: locked arXiv:2408.07818v3, complete printed pages 28--34,
Definitions 3.8 and 3.22 and the actual preimage sum in (3.4).

The TWO specified flows are assumed genuinely conjugate at every initial
configuration and time. Evaluating those trajectories derives terminal
flow-map covariance; full reduction-certificate transport derives support
covariance. Only summability for the actual source indicator-times-input is
needed. Its coordinate pullback is the literal target indicator-times-input,
so target summability is proved before comparing real operators.

The unsigned operator is the actual raw transport after the indicator, not
the absolute value of a signed answer. Signed covariance then uses the
existing exact overlap-atom parity theorem. There are no target convergence,
operator-equality, well-formedness, measurability or integrability premises.
This does not construct trajectory conjugacy or claim integral covariance,
quotient descent, or a quantitative weighted estimate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeDataIso

open Boltzmann.HardSphere
open scoped NNReal

noncomputable section

variable {d : ℕ} {source target : MoleculeData} {epsilon : ℝ}
    {sourcePrescribed : MoleculePrescriptionPredicate d source epsilon}
    {targetPrescribed : MoleculePrescriptionPredicate d target epsilon}
    (iso : MoleculeDataIso source target)
    (sourceFlow : CertifiedMoleculePrescribedDynamics d source epsilon sourcePrescribed)
    (targetFlow : CertifiedMoleculePrescribedDynamics d target epsilon targetPrescribed)
    (tau : PositiveLayerWidth)
    (htrajectory : ∀ z0,
      TrajectoryConjugate
        (sourceFlow.trajectory (iso.configurationEquiv d z0))
        (targetFlow.trajectory z0) iso.lineFinEquiv)

include htrajectory

private theorem terminalFlowMap_conjugacy_of_trajectory :
    ∀ z, iso.configurationEquiv d
        (targetFlow.flowMap (associatedTransportTime source tau.1) z) =
      sourceFlow.flowMap (associatedTransportTime source tau.1)
        (iso.configurationEquiv d z) := by
  intro z
  funext i
  exact (htrajectory z (associatedTransportTime source tau.1) i).symm

private theorem indicatorInput_comp_configurationEquiv
    (q : Boltzmann.Configuration d source.incidence.lineCount → ℝ) :
    moleculeIndicatorOperator targetFlow
        (reducesByAssociatedTopologicalReductionCertificate d target epsilon tau)
        (q ∘ iso.configurationEquiv d) =
      (moleculeIndicatorOperator sourceFlow
        (reducesByAssociatedTopologicalReductionCertificate d source epsilon tau) q) ∘
          iso.configurationEquiv d := by
  funext z
  simp only [moleculeIndicatorOperator, Function.comp_apply,
    iso.moleculeReductionIndicator_comp_configurationEquiv
      sourceFlow targetFlow tau htrajectory z]

/-- Source summability for the actual supported input supplies target
summability for its literal coordinate pullback. -/
theorem associatedTransportSummable_comp_configurationEquiv
    (q : Boltzmann.Configuration d source.incidence.lineCount → ℝ)
    (hsummable : AssociatedTransportSummable sourceFlow
      (reducesByAssociatedTopologicalReductionCertificate d source epsilon tau) tau q) :
    AssociatedTransportSummable targetFlow
      (reducesByAssociatedTopologicalReductionCertificate d target epsilon tau) tau
      (q ∘ iso.configurationEquiv d) := by
  unfold AssociatedTransportSummable
  rw [indicatorInput_comp_configurationEquiv iso sourceFlow targetFlow tau htrajectory q]
  exact iso.modifiedFlowFiberSummable_comp_configurationEquiv sourceFlow targetFlow tau
    (terminalFlowMap_conjugacy_of_trajectory iso sourceFlow targetFlow tau htrajectory)
    (moleculeIndicatorOperator sourceFlow
      (reducesByAssociatedTopologicalReductionCertificate d source epsilon tau) q)
    hsummable

/-- The actual unsigned supported-flow operators agree, with target
summability genuinely derived from the source input. -/
theorem absoluteAssociatedTransportOperator_comp_configurationEquiv
    (q : Boltzmann.Configuration d source.incidence.lineCount → ℝ)
    (hsummable : AssociatedTransportSummable sourceFlow
      (reducesByAssociatedTopologicalReductionCertificate d source epsilon tau) tau q)
    (z : Boltzmann.Configuration d target.incidence.lineCount) :
    absoluteAssociatedTransportOperator targetFlow
        (reducesByAssociatedTopologicalReductionCertificate d target epsilon tau) tau
        (q ∘ iso.configurationEquiv d)
        (iso.associatedTransportSummable_comp_configurationEquiv
          sourceFlow targetFlow tau htrajectory q hsummable) z =
      absoluteAssociatedTransportOperator sourceFlow
        (reducesByAssociatedTopologicalReductionCertificate d source epsilon tau) tau q
        hsummable (iso.configurationEquiv d z) := by
  have hraw := iso.modifiedFlowOperator_comp_configurationEquiv sourceFlow targetFlow tau
    (terminalFlowMap_conjugacy_of_trajectory iso sourceFlow targetFlow tau htrajectory)
    (moleculeIndicatorOperator sourceFlow
      (reducesByAssociatedTopologicalReductionCertificate d source epsilon tau) q)
    hsummable z
  simpa only [absoluteAssociatedTransportOperator,
    ← indicatorInput_comp_configurationEquiv iso sourceFlow targetFlow tau htrajectory q]
    using hraw

/-- The signed supported-flow operators agree using the actual preserved
overlap-atom sign, not a separate signed-covariance assumption. -/
theorem associatedTransportOperator_comp_configurationEquiv
    (q : Boltzmann.Configuration d source.incidence.lineCount → ℝ)
    (hsummable : AssociatedTransportSummable sourceFlow
      (reducesByAssociatedTopologicalReductionCertificate d source epsilon tau) tau q)
    (z : Boltzmann.Configuration d target.incidence.lineCount) :
    associatedTransportOperator targetFlow
        (reducesByAssociatedTopologicalReductionCertificate d target epsilon tau) tau
        (q ∘ iso.configurationEquiv d)
        (iso.associatedTransportSummable_comp_configurationEquiv
          sourceFlow targetFlow tau htrajectory q hsummable) z =
      associatedTransportOperator sourceFlow
        (reducesByAssociatedTopologicalReductionCertificate d source epsilon tau) tau q
        hsummable (iso.configurationEquiv d z) := by
  simp only [associatedTransportOperator,
    overlapAtomSign_eq_of_moleculeDataIso iso,
    iso.absoluteAssociatedTransportOperator_comp_configurationEquiv
      sourceFlow targetFlow tau htrajectory q hsummable z]

end

end Boltzmann.Molecule.MoleculeDataIso
