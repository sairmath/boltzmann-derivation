module

public import Boltzmann.HardSphere.Section5InitialGainMarkedInputNaturality
public import Boltzmann.HardSphere.Section5ActualMarkedClassPaperBound

/-!
# The corrected first PAPER step on the actual chosen source

The original complete native PAPER covariance is applied to the actual
marked isomorphism. The initial forest identity is proved from its real
links and complete previous subset. Root labels, the epsilon coefficient,
the original nonroot integral and every chronological PAPER factor remain.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule
open Section5InitialGainForestWeight Section5InitialGainMarkedInputNaturality
open Definition317ActualGeometricDynamics
open scoped NNReal
noncomputable section

variable {d N K : ℕ} {parameters : Definition57Parameters} {Q : Finset ℕ}
  {source target : Definition514MarkedExactFAtRoot parameters 1 Q}
  (iso : Definition514MarkedExactFAtRootIso source target)
  (first : Equation571InitialGainForest source.previousLabels)
  (second : Equation571InitialGainForest target.previousLabels)
  (firstRealizes : first.linkForest.Realizes source.molecule.1)
  (secondRealizes : second.linkForest.Realizes target.molecule.1)
  (sourceDeleted : AllODeletedCMolecule source.molecule.1.data)
  (targetDeleted : AllODeletedCMolecule target.molecule.1.data)
  (sourceBounds : ∀ line, source.molecule.1.labels line ∈ Finset.Icc 1 N)
  (targetBounds : ∀ line, target.molecule.1.labels line ∈ Finset.Icc 1 K)
  (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
  (fA : ApproximateOneParticleDensity d) (factor : PhasePoint d → ℝ)
  (convention : InitialLinkBoundaryConvention)

include iso firstRealizes secondRealizes in
/-- The actual chosen first source retains its complete corrected initial
input and full PAPER root integral, with coefficient one. -/
theorem ae_markedInitialGainPaperStep_natural :
    ∀ᵐ root : Definition514RootLabelConfiguration d Q ∂volume,
      (∫ nonroot : MoleculeNonrootConfiguration d source.molecule.1.data,
        markedPaperStepKernel source sourceDeleted sourceBounds hd positive tau factor
          (initialGainForestInput first epsilon fA (fun _ => convention)) root nonroot) =
      ∫ nonroot : MoleculeNonrootConfiguration d target.molecule.1.data,
        markedPaperStepKernel target targetDeleted targetBounds hd positive tau factor
          (initialGainForestInput second epsilon fA (fun _ => convention)) root nonroot := by
  let firstM := definition514MarkedOneLayerMolecule source
  let secondM := definition514MarkedOneLayerMolecule target
  let firstIndex := definition57ExactPaperOAtomIndexing_of_forest firstM source.molecule.2.1.2.2.2.2.2
  let secondIndex := definition57ExactPaperOAtomIndexing_of_forest secondM target.molecule.2.1.2.2.2.2.2
  let sourceInput := definition514MarkedEquation542Input d source factor
    (initialGainForestInput first epsilon fA (fun _ => convention))
  let targetInput := definition514MarkedEquation542Input d target factor
    (initialGainForestInput second epsilon fA (fun _ => convention))
  have inputRead : targetInput = fun native => sourceInput (iso.moleculeIso.dataIso.configurationEquiv d native) := by
    funext native
    exact markedInitialGainInput_natural iso first second firstRealizes secondRealizes
      epsilon fA factor convention native
  have nativeRead := ae_nativePaperRootIntegral_dataIso firstM secondM sourceDeleted targetDeleted
    sourceBounds targetBounds iso.moleculeIso.dataIso hd positive parameters.Lambda parameters.Gamma
    tau firstIndex secondIndex sourceInput
  have labelRead :=
    (definition514RootConfigurationOfLabels_measurePreserving target d).quasiMeasurePreserving.ae nativeRead
  have rootRead (root : Definition514RootLabelConfiguration d Q) :
      iso.moleculeIso.dataIso.rootConfigurationMeasurableEquiv d
          (definition514RootConfigurationOfLabels d target root) =
        definition514RootConfigurationOfLabels d source root := by
    funext line
    rw [MoleculeDataIso.rootConfigurationMeasurableEquiv_apply]
    unfold definition514RootConfigurationOfLabels
    apply congrArg root
    apply Subtype.ext
    exact iso.moleculeIso.rootLabel_map line.1 line.2
  filter_upwards [labelRead] with root equal
  unfold markedPaperStepKernel
  rw [integral_const_mul, integral_const_mul]
  change associatedIntegralEpsilonFactor d source.molecule.1.data epsilon *
      (∫ nonroot : MoleculeNonrootConfiguration d source.molecule.1.data,
        phaseFiberSumReal
          (fun initial => geometricTrajectory sourceDeleted Identity.equivFin hd positive tau initial tau.1)
          (fun initial => canonicalNativePaperWeight firstM sourceDeleted sourceBounds hd positive
            parameters.Lambda parameters.Gamma tau firstIndex initial * sourceInput initial)
          (assembleMoleculeConfiguration Identity.equivFin
            (definition514RootConfigurationOfLabels d source root, nonroot))) =
    associatedIntegralEpsilonFactor d target.molecule.1.data epsilon *
      ∫ nonroot : MoleculeNonrootConfiguration d target.molecule.1.data,
        phaseFiberSumReal
          (fun initial => geometricTrajectory targetDeleted Identity.equivFin hd positive tau initial tau.1)
          (fun initial => canonicalNativePaperWeight secondM targetDeleted targetBounds hd positive
            parameters.Lambda parameters.Gamma tau secondIndex initial * targetInput initial)
          (assembleMoleculeConfiguration Identity.equivFin
            (definition514RootConfigurationOfLabels d target root, nonroot))
  rw [inputRead]
  let firstIntegral (nativeRoot : MoleculeRootConfiguration d source.molecule.1.data) : ℝ :=
    associatedIntegralEpsilonFactor d source.molecule.1.data epsilon *
      ∫ nonroot : MoleculeNonrootConfiguration d source.molecule.1.data,
        phaseFiberSumReal
          (fun initial => geometricTrajectory sourceDeleted Identity.equivFin hd positive tau initial tau.1)
          (fun initial => canonicalNativePaperWeight firstM sourceDeleted sourceBounds hd positive
            parameters.Lambda parameters.Gamma tau firstIndex initial * sourceInput initial)
          (assembleMoleculeConfiguration Identity.equivFin (nativeRoot, nonroot))
  exact (congrArg firstIntegral (rootRead root)).symm.trans equal

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
