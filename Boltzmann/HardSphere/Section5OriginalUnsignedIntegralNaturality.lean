module

public import Boltzmann.HardSphere.Section5OriginalUnsignedOperatorNaturality
public import Boltzmann.Molecule.AssociatedIntegralRootNonrootFubini
public import Boltzmann.Molecule.AssociatedInputQNaturality

/-!
# Actual unsigned absolute-Q integral under the original molecule map

The actual original operator comparison is pulled into the genuine
root/nonroot coordinates. Only the true nonroot coordinate equivalence is
integrated out. The root map, original epsilon power, full absolute-Q
birth factors and transported initial-link boundary are retained. One
root conull set works before all density and boundary choices; infinite
nonnegative integrals are included.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5OriginalUnsignedIntegralNaturality
open Classical Boltzmann.Molecule MeasureTheory
open Section5OriginalUnsignedOperatorNaturality
open scoped NNReal ENNReal
noncomputable section

/-- Original epsilon-weighted nonroot integral of the actual unsigned
mixed operator applied to the full absolute Q with its actual boundary. -/
def originalUnsignedIntegral {data : MoleculeData}
    (deleted : AllODeletedCMolecule data) (labels : NormalizedLineLabeling data.incidence)
    (lowest : 1 ≤ data.layers.bounds.ellLo)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (fA : ApproximateOneParticleDensity d)
    (boundary : data.incidence.Link → InitialLinkBoundaryConvention)
    (root : MoleculeRootConfiguration d data) : ℝ≥0∞ :=
  ENNReal.ofReal (associatedIntegralEpsilonFactor d data epsilon) *
    ∫⁻ nonroot : MoleculeNonrootConfiguration d data, ENNReal.ofReal
      (originalUnsignedOperator deleted labels hd positive tau
        (absoluteAssociatedInputQ lowest labels tau fA
          (AdmissibleInitialLinkFactor.ofBoundary deleted.deletion.source_wellFormed labels epsilon boundary))
        (assembleMoleculeConfiguration labels (root, nonroot)))

/-- The genuine unsigned integral is natural AE in the actual target
root coordinates, with the source root transported by the exact root-line
map. The target boundary is the SAME source choice pulled through the
inverse actual link equivalence. ONE root conull set precedes ALL fA and
boundary choices; no finiteness or summability premise is supplied. -/
theorem ae_originalUnsignedIntegral_iso
    {source target : MoleculeData} (iso : MoleculeDataIso source target)
    (first : AllODeletedCMolecule source) (second : AllODeletedCMolecule target)
    (sourceLabels : NormalizedLineLabeling source.incidence)
    (targetLabels : NormalizedLineLabeling target.incidence)
    (compatible : iso.NormalizedLineLabelingCompatible sourceLabels targetLabels)
    (lowest : 1 ≤ source.layers.bounds.ellLo)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth) :
    ∀ᵐ root : MoleculeRootConfiguration d target ∂volume,
      ∀ (fA : ApproximateOneParticleDensity d)
        (boundary : source.incidence.Link → InitialLinkBoundaryConvention),
        originalUnsignedIntegral first sourceLabels lowest hd positive tau fA boundary
            (iso.rootConfigurationMeasurableEquiv d root) =
          originalUnsignedIntegral second targetLabels (iso.ellLo_eq ▸ lowest) hd positive tau fA
            (fun link => boundary (iso.incidenceIso.linkEquiv.symm link)) root := by
  haveI : SigmaFinite (volume : Measure (MoleculeRootConfiguration d target)) := Measure.pi.sigmaFinite _
  haveI : SigmaFinite (volume : Measure (MoleculeNonrootConfiguration d target)) := Measure.pi.sigmaFinite _
  let chart := moleculeConfigurationSplitMeasurableEquiv d target targetLabels
  have inversePreserving : MeasurePreserving chart.symm
      ((volume : Measure (MoleculeRootConfiguration d target)).prod
        (volume : Measure (MoleculeNonrootConfiguration d target)))
      (volume : Measure (Configuration d target.incidence.lineCount)) :=
    (measurePreserving_moleculeConfigurationSplitMeasurableEquiv d target targetLabels).symm
  have operators := ae_originalUnsignedOperator_iso iso first second sourceLabels targetLabels compatible hd positive tau
  have productGood := inversePreserving.quasiMeasurePreserving.ae operators
  filter_upwards [Measure.ae_ae_of_ae_prod productGood] with root good
  intro fA boundary
  let sourceQ := absoluteAssociatedInputQ lowest sourceLabels tau fA
    (AdmissibleInitialLinkFactor.ofBoundary first.deletion.source_wellFormed sourceLabels epsilon boundary)
  let targetQ := absoluteAssociatedInputQ (iso.ellLo_eq ▸ lowest) targetLabels tau fA
    (AdmissibleInitialLinkFactor.ofBoundary second.deletion.source_wellFormed targetLabels epsilon
      (fun link => boundary (iso.incidenceIso.linkEquiv.symm link)))
  have inputEq : sourceQ ∘ iso.configurationEquiv d = targetQ := by
    funext initial
    exact iso.absoluteAssociatedInputQ_ofBoundary_comp_configurationEquiv first.deletion.source_wellFormed
      second.deletion.source_wellFormed lowest sourceLabels targetLabels compatible tau epsilon fA boundary initial
  let sourceIntegrand := fun nonroot : MoleculeNonrootConfiguration d source => ENNReal.ofReal
    (originalUnsignedOperator first sourceLabels hd positive tau sourceQ
      (assembleMoleculeConfiguration sourceLabels (iso.rootConfigurationMeasurableEquiv d root, nonroot)))
  let targetIntegrand := fun nonroot : MoleculeNonrootConfiguration d target => ENNReal.ofReal
    (originalUnsignedOperator second targetLabels hd positive tau targetQ
      (assembleMoleculeConfiguration targetLabels (root, nonroot)))
  have sectionEq : (fun nonroot => sourceIntegrand (iso.nonrootConfigurationMeasurableEquiv d nonroot)) =ᵐ[volume]
      targetIntegrand := by
    filter_upwards [good] with nonroot equal
    have result := equal sourceQ
    rw [inputEq] at result
    change originalUnsignedOperator first sourceLabels hd positive tau sourceQ
        (iso.configurationEquiv d ((moleculeConfigurationSplitMeasurableEquiv d target targetLabels).symm (root, nonroot))) =
      originalUnsignedOperator second targetLabels hd positive tau targetQ
        ((moleculeConfigurationSplitMeasurableEquiv d target targetLabels).symm (root, nonroot)) at result
    rw [moleculeConfigurationSplitMeasurableEquiv_symm_apply,
      iso.configurationEquiv_assemble_of_compatible d sourceLabels targetLabels compatible] at result
    exact congrArg ENNReal.ofReal result
  have integralEq : (∫⁻ nonroot, sourceIntegrand nonroot) = ∫⁻ nonroot, targetIntegrand nonroot := by
    calc
      _ = ∫⁻ nonroot, sourceIntegrand (iso.nonrootConfigurationMeasurableEquiv d nonroot) :=
        ((iso.measurePreserving_nonrootConfigurationMeasurableEquiv d).lintegral_comp_emb
          (iso.nonrootConfigurationMeasurableEquiv d).measurableEmbedding sourceIntegrand).symm
      _ = _ := lintegral_congr_ae sectionEq
  change ENNReal.ofReal (associatedIntegralEpsilonFactor d source epsilon) * (∫⁻ nonroot, sourceIntegrand nonroot) =
    ENNReal.ofReal (associatedIntegralEpsilonFactor d target epsilon) * (∫⁻ nonroot, targetIntegrand nonroot)
  rw [MoleculeDataIso.associatedIntegralEpsilonFactor_eq d iso epsilon, integralEq]

end
end Boltzmann.HardSphere.Section5OriginalUnsignedIntegralNaturality
