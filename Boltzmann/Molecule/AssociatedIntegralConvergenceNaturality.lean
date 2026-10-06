module

public import Boltzmann.Molecule.AssociatedOperatorNaturality
public import Boltzmann.Molecule.AssociatedInputQNaturality

/-!
# Actual associated-integral covariance from source-only convergence

Source: locked arXiv:2408.07818v3, complete printed pages 28--34,
especially (3.4) and Definitions 3.22--3.23, equations (3.8)--(3.13).

The TWO specified flows are related by an explicit all-input, all-time
coordinate trajectory conjugacy. This is a genuine remaining premise,
not a consequence of a data isomorphism or certificate extensionality.
The actual reduction support and both input-specific flow sums are
transported by proved theorems. Exact root/nonroot assembly and product
Lebesgue reindexing then derive BOTH target nonroot integrabilities from
source convergence alone, before asserting either real integral equality.

The literal-Q consumer uses the same tau, epsilon and fA, actual compatible
flow charts and the transported initial-link boundary choice. No desired
operator, input or integral equality, target convergence, finite raw fibers,
universal summability, Gaussian bound or rate is supplied. The unsigned
integral applies unsigned transport to |Q|, not abs to the signed result.
No trajectory existence/uniqueness, weighted (5.88), global quotient
descent or main-estimate conclusion is asserted.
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
    (tau : PositiveLayerWidth)
    (compatible : iso.NormalizedLineLabelingCompatible
      sourceFlow.dynamics.labels targetFlow.dynamics.labels)
    (htrajectory : ∀ z0,
      TrajectoryConjugate
        (sourceFlow.trajectory (iso.configurationEquiv d z0))
        (targetFlow.trajectory z0) iso.lineFinEquiv)

local notation "sourceRed" =>
  reducesByAssociatedTopologicalReductionCertificate d source epsilon tau
local notation "targetRed" =>
  reducesByAssociatedTopologicalReductionCertificate d target epsilon tau

include compatible htrajectory

/-- Both target convergence certificates and the two actual associated
integrals follow from source-only convergence under genuine conjugacy. -/
theorem exists_associatedIntegralConvergence_and_integrals_eq
    (q : Boltzmann.Configuration d source.incidence.lineCount → ℝ)
    (convergence : AssociatedIntegralConvergence sourceFlow sourceRed tau q) :
    ∃ targetConvergence : AssociatedIntegralConvergence targetFlow targetRed tau
        (q ∘ iso.configurationEquiv d),
      ∀ root : MoleculeRootConfiguration d target,
        associatedIntegralOfInput sourceFlow sourceRed tau q convergence
            (iso.rootConfigurationMeasurableEquiv d root) =
          associatedIntegralOfInput targetFlow targetRed tau
            (q ∘ iso.configurationEquiv d) targetConvergence root ∧
        absoluteAssociatedIntegralOfInput sourceFlow sourceRed tau q convergence
            (iso.rootConfigurationMeasurableEquiv d root) =
          absoluteAssociatedIntegralOfInput targetFlow targetRed tau
            (q ∘ iso.configurationEquiv d) targetConvergence root := by
  let hs := iso.associatedTransportSummable_comp_configurationEquiv
    sourceFlow targetFlow tau htrajectory q convergence.signedSummable
  let hu := iso.associatedTransportSummable_comp_configurationEquiv
    sourceFlow targetFlow tau htrajectory (fun z ↦ |q z|) convergence.unsignedSummable
  let s := associatedTransportOperator sourceFlow sourceRed tau q convergence.signedSummable
  let a := absoluteAssociatedTransportOperator sourceFlow sourceRed tau
    (fun z ↦ |q z|) convergence.unsignedSummable
  let st := associatedTransportOperator targetFlow targetRed tau
    (q ∘ iso.configurationEquiv d) hs
  let ut := absoluteAssociatedTransportOperator targetFlow targetRed tau
    (fun z ↦ |(q ∘ iso.configurationEquiv d) z|) hu
  have hslices (root : MoleculeRootConfiguration d target) :
      (fun nonroot ↦ st (assembleMoleculeConfiguration targetFlow.dynamics.labels (root, nonroot))) =
        fun nonroot ↦ s (assembleMoleculeConfiguration sourceFlow.dynamics.labels
          (iso.rootConfigurationMeasurableEquiv d root,
            iso.nonrootConfigurationMeasurableEquiv d nonroot)) := by
    funext nonroot
    calc
      _ = s (iso.configurationEquiv d
          (assembleMoleculeConfiguration targetFlow.dynamics.labels (root, nonroot))) :=
        iso.associatedTransportOperator_comp_configurationEquiv
          sourceFlow targetFlow tau htrajectory q convergence.signedSummable _
      _ = _ := congrArg s (iso.configurationEquiv_assemble_of_compatible d
        sourceFlow.dynamics.labels targetFlow.dynamics.labels compatible root nonroot)
  have haslices (root : MoleculeRootConfiguration d target) :
      (fun nonroot ↦ ut (assembleMoleculeConfiguration targetFlow.dynamics.labels (root, nonroot))) =
        fun nonroot ↦ a (assembleMoleculeConfiguration sourceFlow.dynamics.labels
          (iso.rootConfigurationMeasurableEquiv d root,
            iso.nonrootConfigurationMeasurableEquiv d nonroot)) := by
    funext nonroot
    calc
      _ = a (iso.configurationEquiv d
          (assembleMoleculeConfiguration targetFlow.dynamics.labels (root, nonroot))) :=
        iso.absoluteAssociatedTransportOperator_comp_configurationEquiv
          sourceFlow targetFlow tau htrajectory (fun z ↦ |q z|) convergence.unsignedSummable _
      _ = _ := congrArg a (iso.configurationEquiv_assemble_of_compatible d
        sourceFlow.dynamics.labels targetFlow.dynamics.labels compatible root nonroot)
  let targetConvergence : AssociatedIntegralConvergence targetFlow targetRed tau
      (q ∘ iso.configurationEquiv d) :=
    { signedSummable := hs
      unsignedSummable := hu
      signedIntegrable := fun root ↦ by
        change Integrable (fun nonroot ↦ st
          (assembleMoleculeConfiguration targetFlow.dynamics.labels (root, nonroot)))
        rw [hslices root]
        exact (iso.integrable_comp_nonrootConfigurationMeasurableEquiv_iff d _).mpr
          (convergence.signedIntegrable (iso.rootConfigurationMeasurableEquiv d root))
      unsignedIntegrable := fun root ↦ by
        change Integrable (fun nonroot ↦ ut
          (assembleMoleculeConfiguration targetFlow.dynamics.labels (root, nonroot)))
        rw [haslices root]
        exact (iso.integrable_comp_nonrootConfigurationMeasurableEquiv_iff d _).mpr
          (convergence.unsignedIntegrable (iso.rootConfigurationMeasurableEquiv d root)) }
  refine ⟨targetConvergence, fun root ↦ ⟨?_, ?_⟩⟩
  · change associatedIntegralEpsilonFactor d source epsilon *
        (∫ nonroot, s (assembleMoleculeConfiguration sourceFlow.dynamics.labels
          (iso.rootConfigurationMeasurableEquiv d root, nonroot))) =
      associatedIntegralEpsilonFactor d target epsilon *
        (∫ nonroot, st (assembleMoleculeConfiguration targetFlow.dynamics.labels (root, nonroot)))
    rw [hslices root, iso.associatedIntegralEpsilonFactor_eq d epsilon]
    exact congrArg (fun value : ℝ ↦ associatedIntegralEpsilonFactor d source epsilon * value)
      (iso.integral_comp_nonrootConfigurationMeasurableEquiv d
        (fun nonroot ↦ s (assembleMoleculeConfiguration sourceFlow.dynamics.labels
          (iso.rootConfigurationMeasurableEquiv d root, nonroot)))).symm
  · change associatedIntegralEpsilonFactor d source epsilon *
        (∫ nonroot, a (assembleMoleculeConfiguration sourceFlow.dynamics.labels
          (iso.rootConfigurationMeasurableEquiv d root, nonroot))) =
      associatedIntegralEpsilonFactor d target epsilon *
        (∫ nonroot, ut (assembleMoleculeConfiguration targetFlow.dynamics.labels (root, nonroot)))
    rw [haslices root, iso.associatedIntegralEpsilonFactor_eq d epsilon]
    exact congrArg (fun value : ℝ ↦ associatedIntegralEpsilonFactor d source epsilon * value)
      (iso.integral_comp_nonrootConfigurationMeasurableEquiv d
        (fun nonroot ↦ a (assembleMoleculeConfiguration sourceFlow.dynamics.labels
          (iso.rootConfigurationMeasurableEquiv d root, nonroot)))).symm

/-- The literal Q and |Q| integrals of the TWO specified conjugate flows
have derived target convergence and exact covariance with the same inputs. -/
theorem exists_associatedMoleculeIntegralConvergence_and_integrals_eq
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
  have hq :
      associatedInputQ hLo sourceFlow.dynamics.labels tau fA
          (AdmissibleInitialLinkFactor.ofBoundary sourceWF sourceFlow.dynamics.labels epsilon boundary)
          ∘ iso.configurationEquiv d =
        associatedInputQ (iso.ellLo_eq ▸ hLo) targetFlow.dynamics.labels tau fA
          (AdmissibleInitialLinkFactor.ofBoundary targetWF targetFlow.dynamics.labels epsilon
            (fun link ↦ boundary (iso.incidenceIso.linkEquiv.symm link))) := by
    funext z
    exact iso.associatedInputQ_ofBoundary_comp_configurationEquiv sourceWF targetWF hLo
      sourceFlow.dynamics.labels targetFlow.dynamics.labels compatible tau epsilon fA boundary z
  simpa only [AssociatedMoleculeIntegralConvergence, associatedMoleculeIntegral,
    absoluteAssociatedMoleculeIntegral, hq] using
      iso.exists_associatedIntegralConvergence_and_integrals_eq sourceFlow targetFlow tau
        compatible htrajectory
        (associatedInputQ hLo sourceFlow.dynamics.labels tau fA
          (AdmissibleInitialLinkFactor.ofBoundary sourceWF sourceFlow.dynamics.labels epsilon boundary))
        convergence

end

end Boltzmann.Molecule.MoleculeDataIso
