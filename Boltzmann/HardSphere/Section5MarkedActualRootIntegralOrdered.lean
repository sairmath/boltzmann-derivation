module

public import Boltzmann.HardSphere.Section5MarkedActualNativeOrdered
public import Boltzmann.Molecule.AssociatedIntegralRootNonrootFubini

/-!
# Actual marked root integrals under the ordered component map

For a fixed density, the complete actual native operator covariance passes
through the original root/nonroot product chart. Fubini leaves an actual
root conull set, and the data map reindexes the integrated nonroot variables
without changing the associated-integral epsilon factor. Root labels and
ambient root thresholds may change. No prescribed root slice, integrability
premise or pointwise equation-(5.15) certificate is used.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5ActualAE.Topological

open Classical MeasureTheory Boltzmann.Molecule

noncomputable section

variable {N K ell s t : ℕ} {parameters : Definition57Parameters} {s_le_N : s ≤ N} {t_le_K : t ≤ K}
  {first : Definition510Equation525526PhysicalSplitBoundary N ell s parameters s_le_N}
  {second : Definition510Equation525526PhysicalSplitBoundary K ell t parameters t_le_K}
  (firstSmall : (definition510RootedTruncatedPenroseData (retainedBaseOriginal first) s_le_N).AllRootComponentsSmall
    parameters.Lambda first.source.2.1.1)
  (secondSmall : (definition510RootedTruncatedPenroseData (retainedBaseOriginal second) t_le_K).AllRootComponentsSmall
    parameters.Lambda second.source.2.1.1)
  (firstH secondH : Finset ℕ)
  (firstRoots : Definition510Equation525PhysicalSourceHasPaperRoots first.source)
  (secondRoots : Definition510Equation525PhysicalSourceHasPaperRoots second.source)
  (firstPart : Option (Definition514SingleRoot ((canonicalSourceSplit first).retainedOwnerMolecule firstSmall) firstH))
  (secondPart : Option (Definition514SingleRoot ((canonicalSourceSplit second).retainedOwnerMolecule secondSmall) secondH))
  (iso : MoleculeDataIso
    (definition514ActualComponentOneLayerMolecule
      ((canonicalSourceSplit first).retainedOwnerMolecule firstSmall) firstH firstPart).molecule.data
    (definition514ActualComponentOneLayerMolecule
      ((canonicalSourceSplit second).retainedOwnerMolecule secondSmall) secondH secondPart).molecule.data)
  (order : ∀ firstLine secondLine :
      (definition514ActualComponentOneLayerMolecule
        ((canonicalSourceSplit first).retainedOwnerMolecule firstSmall) firstH firstPart).molecule.data.incidence.Line,
    (definition514ActualComponentOneLayerMolecule
      ((canonicalSourceSplit second).retainedOwnerMolecule secondSmall) secondH secondPart).molecule.labels
        (iso.incidenceIso.lineEquiv firstLine) <
      (definition514ActualComponentOneLayerMolecule
        ((canonicalSourceSplit second).retainedOwnerMolecule secondSmall) secondH secondPart).molecule.labels
        (iso.incidenceIso.lineEquiv secondLine) ↔
    (definition514ActualComponentOneLayerMolecule
      ((canonicalSourceSplit first).retainedOwnerMolecule firstSmall) firstH firstPart).molecule.labels firstLine <
      (definition514ActualComponentOneLayerMolecule
        ((canonicalSourceSplit first).retainedOwnerMolecule firstSmall) firstH firstPart).molecule.labels secondLine)

set_option quotPrecheck false in
local notation "firstData" => (definition514ActualComponentOneLayerMolecule
  ((canonicalSourceSplit first).retainedOwnerMolecule firstSmall) firstH firstPart).molecule.data
set_option quotPrecheck false in
local notation "secondData" => (definition514ActualComponentOneLayerMolecule
  ((canonicalSourceSplit second).retainedOwnerMolecule secondSmall) secondH secondPart).molecule.data

variable {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)

include order in
/-- The complete actual signed associated root integral follows the ordered
data map at almost every original target root, for the displayed fixed density.
Both epsilon factors and the literal nonroot integration carriers are retained. -/
theorem ae_markedActualRootIntegral_ordered
    (density : Configuration d (firstData).incidence.lineCount → ℝ) :
    ∀ᵐ root : MoleculeRootConfiguration d secondData ∂volume,
      associatedIntegralEpsilonFactor d firstData epsilon *
          (∫ nonroot : MoleculeNonrootConfiguration d firstData,
            markedActualNativeLocalOperator first firstSmall firstH firstRoots hd positive tau firstPart density
              (assembleMoleculeConfiguration (MoleculeDataIso.canonicalNormalizedLineLabeling firstData)
                (iso.rootConfigurationMeasurableEquiv d root, nonroot))) =
        associatedIntegralEpsilonFactor d secondData epsilon *
          ∫ nonroot : MoleculeNonrootConfiguration d secondData,
            markedActualNativeLocalOperator second secondSmall secondH secondRoots hd positive tau secondPart
              (fun initial => density (iso.configurationEquiv d initial))
              (assembleMoleculeConfiguration (MoleculeDataIso.canonicalNormalizedLineLabeling secondData)
                (root, nonroot)) := by
  haveI : SigmaFinite (volume : Measure (MoleculeRootConfiguration d secondData)) := Measure.pi.sigmaFinite _
  haveI : SigmaFinite (volume : Measure (MoleculeNonrootConfiguration d secondData)) := Measure.pi.sigmaFinite _
  let firstOperator := markedActualNativeLocalOperator first firstSmall firstH firstRoots hd positive tau firstPart density
  let secondOperator := markedActualNativeLocalOperator second secondSmall secondH secondRoots hd positive tau secondPart
    (fun initial => density (iso.configurationEquiv d initial))
  have native : (fun output => firstOperator (iso.configurationEquiv d output)) =ᵐ[volume] secondOperator := by
    filter_upwards [ae_markedActualNativeLocalOperator_ordered firstSmall secondSmall firstH secondH
      firstRoots secondRoots firstPart secondPart iso order hd positive tau] with output equal
    exact equal density
  let labels := MoleculeDataIso.canonicalNormalizedLineLabeling secondData
  let chart := moleculeConfigurationSplitMeasurableEquiv d secondData labels
  have joint := ((measurePreserving_moleculeConfigurationSplitMeasurableEquiv d secondData labels).symm chart).quasiMeasurePreserving.ae native
  filter_upwards [Measure.ae_ae_of_ae_prod joint] with root equal
  let firstIntegrand := fun nonroot : MoleculeNonrootConfiguration d firstData =>
    firstOperator (assembleMoleculeConfiguration (MoleculeDataIso.canonicalNormalizedLineLabeling firstData)
      (iso.rootConfigurationMeasurableEquiv d root, nonroot))
  let secondIntegrand := fun nonroot : MoleculeNonrootConfiguration d secondData =>
    secondOperator (assembleMoleculeConfiguration labels (root, nonroot))
  have sectionEq : (fun nonroot => firstIntegrand (iso.nonrootConfigurationMeasurableEquiv d nonroot)) =ᵐ[volume]
      secondIntegrand := by
    filter_upwards [equal] with nonroot law
    change firstOperator (iso.configurationEquiv d (chart.symm (root, nonroot))) =
      secondOperator (chart.symm (root, nonroot)) at law
    rw [moleculeConfigurationSplitMeasurableEquiv_symm_apply,
      iso.configurationEquiv_assemble_canonical_target] at law
    exact law
  have integralEq : (∫ nonroot, firstIntegrand nonroot) = ∫ nonroot, secondIntegrand nonroot :=
    (iso.integral_comp_nonrootConfigurationMeasurableEquiv d firstIntegrand).symm.trans
      (integral_congr_ae sectionEq)
  change associatedIntegralEpsilonFactor d firstData epsilon * (∫ nonroot, firstIntegrand nonroot) =
    associatedIntegralEpsilonFactor d secondData epsilon * (∫ nonroot, secondIntegrand nonroot)
  rw [iso.associatedIntegralEpsilonFactor_eq d epsilon, integralEq]

end

end Boltzmann.HardSphere.Section5ActualAE.Topological
