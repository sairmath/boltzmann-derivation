module

public import Boltzmann.HardSphere.ModifiedDynamicsCertificateTransport
public import Boltzmann.Molecule.AssociatedIntegralConvergenceNaturality

/-!
# Actual associated integrals from governing compatibility and target uniqueness

Source: locked arXiv:2408.07818v3, complete printed pages 28--34,
Definition 3.15, Remark 3.16 and Definitions 3.22--3.23.

The actual source modified certificate is reindexed, retaining its pointwise
free-flight equation and collision iff. Uniqueness at the SAME target gate
and initial point then identifies this genuine certificate with the selected
target. Thus trajectory conjugacy is derived, not supplied as a premise.

For all initial points this feeds the source-only convergence bridge for
the literal Q and |Q| inputs, with the same epsilon, tau, fA and boundary
transport. No target convergence or desired integral equality is assumed.
Compatibility of the two actual governing properties, their compatible
stored charts, all-point target well-definedness and source convergence
remain explicit inputs. This does not construct physical oracle compatibility
or uniqueness, infer all-point facts from AE facts, or prove weighted (5.88).
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeDataIso

open Boltzmann.HardSphere MeasureTheory
open scoped NNReal

noncomputable section

variable {d : ℕ} {source target : MoleculeData} {epsilon : ℝ}
    {sourcePrescribed : MoleculePrescriptionPredicate d source epsilon}
    {targetPrescribed : MoleculePrescriptionPredicate d target epsilon}
    (iso : MoleculeDataIso source target)
    (sourceFlow : CertifiedMoleculePrescribedDynamics d source epsilon sourcePrescribed)
    (targetFlow : CertifiedMoleculePrescribedDynamics d target epsilon targetPrescribed)
    (hgate : ∀ (t : ℝ≥0)
      (historyS : AdmissibleHistory d source.incidence.lineCount epsilon t)
      (historyT : AdmissibleHistory d target.incidence.lineCount epsilon t),
      (∀ (s : HistoryTime t) (i : Fin source.incidence.lineCount),
        historyS.1 s i = historyT.1 s (iso.lineFinEquiv i)) →
      ∀ pair : DistinctParticlePair source.incidence.lineCount,
        sourceFlow.dynamics.governingProperty t historyS pair =
          targetFlow.dynamics.governingProperty t historyT
            (distinctLabelPairCongr iso.lineFinEquiv pair))

include hgate

/-- Actual selected trajectories are conjugate at this initial point once
the target gate is well defined there and the two actual gates agree on
coordinate-conjugate admissible histories. -/
theorem trajectoryConjugate_of_governing_compatibility_and_wellDefinedAt
    (z0 : Boltzmann.Configuration d target.incidence.lineCount)
    (hunique : ModifiedDynamicsWellDefinedAt epsilon
      targetFlow.dynamics.governingProperty z0) :
    TrajectoryConjugate
      (sourceFlow.trajectory (iso.configurationEquiv d z0))
      (targetFlow.trajectory z0) iso.lineFinEquiv := by
  exact ModifiedDynamicsCertificate.trajectoryConjugate_of_reindex_wellDefinedAt
    iso.lineFinEquiv
    (sourceFlow.dynamics.realization.certificate (iso.configurationEquiv d z0))
    hgate (targetFlow.dynamics.realization.certificate z0) hunique

variable (tau : PositiveLayerWidth)
    (compatible : iso.NormalizedLineLabelingCompatible
      sourceFlow.dynamics.labels targetFlow.dynamics.labels)
    (hunique : ∀ z0, ModifiedDynamicsWellDefinedAt epsilon
      targetFlow.dynamics.governingProperty z0)

local notation "sourceRed" =>
  reducesByAssociatedTopologicalReductionCertificate d source epsilon tau
local notation "targetRed" =>
  reducesByAssociatedTopologicalReductionCertificate d target epsilon tau

include compatible hunique

/-- Both literal associated integrals and target convergence follow without
an assumed trajectory-conjugacy family. Actual gate compatibility and
all-point uniqueness at the same target gate remain explicit. -/
theorem exists_associatedMoleculeIntegralConvergence_and_integrals_eq_of_governing_compatibility_and_wellDefinedAt
    (sourceWF : source.WellFormed) (targetWF : target.WellFormed)
    (hLo : 1 ≤ source.layers.bounds.ellLo)
    (fA : ApproximateOneParticleDensity d)
    (boundary : source.incidence.Link → InitialLinkBoundaryConvention)
    (convergence : AssociatedMoleculeIntegralConvergence sourceFlow sourceRed hLo tau fA
      (AdmissibleInitialLinkFactor.ofBoundary sourceWF sourceFlow.dynamics.labels epsilon boundary)) :
    ∃ targetConvergence : AssociatedMoleculeIntegralConvergence targetFlow targetRed
        (iso.ellLo_eq ▸ hLo) tau fA
        (AdmissibleInitialLinkFactor.ofBoundary targetWF targetFlow.dynamics.labels epsilon
          (fun link ↦ boundary (iso.incidenceIso.linkEquiv.symm link))),
      ∀ root : MoleculeRootConfiguration d target,
        associatedMoleculeIntegral sourceFlow sourceRed hLo tau fA
            (AdmissibleInitialLinkFactor.ofBoundary sourceWF sourceFlow.dynamics.labels epsilon boundary)
            convergence (iso.rootConfigurationMeasurableEquiv d root) =
          associatedMoleculeIntegral targetFlow targetRed (iso.ellLo_eq ▸ hLo) tau fA
            (AdmissibleInitialLinkFactor.ofBoundary targetWF targetFlow.dynamics.labels epsilon
              (fun link ↦ boundary (iso.incidenceIso.linkEquiv.symm link)))
            targetConvergence root ∧
        absoluteAssociatedMoleculeIntegral sourceFlow sourceRed hLo tau fA
            (AdmissibleInitialLinkFactor.ofBoundary sourceWF sourceFlow.dynamics.labels epsilon boundary)
            convergence (iso.rootConfigurationMeasurableEquiv d root) =
          absoluteAssociatedMoleculeIntegral targetFlow targetRed (iso.ellLo_eq ▸ hLo) tau fA
            (AdmissibleInitialLinkFactor.ofBoundary targetWF targetFlow.dynamics.labels epsilon
              (fun link ↦ boundary (iso.incidenceIso.linkEquiv.symm link)))
            targetConvergence root := by
  exact iso.exists_associatedMoleculeIntegralConvergence_and_integrals_eq
    sourceFlow targetFlow tau compatible
    (fun z0 => iso.trajectoryConjugate_of_governing_compatibility_and_wellDefinedAt
      sourceFlow targetFlow hgate z0 (hunique z0))
    sourceWF targetWF hLo fA boundary convergence

end

end Boltzmann.Molecule.MoleculeDataIso
