module

public import Boltzmann.HardSphere.Definition322GeometricOperatorNaturality
public import Boltzmann.Molecule.AssociatedIntegralRootNonrootFubini
public import Boltzmann.Molecule.AssociatedInputQNaturality
public import Boltzmann.Molecule.DeletedClusterGraphIsomorphism

/-!
# Signed and unsigned geometric integral covariance

Equations (3.10)--(3.13) use the SAME genuine geometric selected flow,
original mixed named support, full birth-clock Q, initial-link boundary,
O-atom sign and epsilon factor. The true root/nonroot product chart pulls
ONE output conull set to ONE root conull set before ALL density and boundary
choices. Only the actual nonroot coordinate equivalence is integrated out.

The signed result gives an iff of the two section-integrability domains
and equality of their Bochner integrals. Outside that domain the real
integrals retain Lean's totalized meaning; integrability at every root is
not asserted. The unsigned ENNReal result includes infinite values and
makes no finiteness premise. Neither result compares geometric dynamics
with the old replay or constructs a physical equation-(5.25) source.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Definition323GeometricIntegralNaturality
open Classical Boltzmann.Molecule MeasureTheory Set
open Definition322323GeometricDynamicsIntegral Definition322GeometricOperatorNaturality
open scoped NNReal ENNReal
noncomputable section

private theorem sign_eq {source target : MoleculeData} (iso : MoleculeDataIso source target) :
    overlapAtomSign source = overlapAtomSign target := by
  unfold overlapAtomSign RawIncidence.overlapAtomNumber
  rw [← source.incidence.deletedClusterGraph_edge_card_eq_overlapAtoms_card,
    ← target.incidence.deletedClusterGraph_edge_card_eq_overlapAtoms_card]
  rw [Fintype.card_congr iso.incidenceIso.oAtomEquiv]

/-- ONE original output conull set precedes ALL real densities. The signed
operator uses the already-proved supported raw-fiber naturality, not an
assumption that selected trajectories agree at all exceptional inputs. -/
theorem ae_geometricSignedOperator_iso
    {source target : MoleculeData} (iso : MoleculeDataIso source target)
    (first : AllODeletedCMolecule source) (second : AllODeletedCMolecule target)
    (sourceLabels : NormalizedLineLabeling source.incidence)
    (targetLabels : NormalizedLineLabeling target.incidence)
    (compatible : iso.NormalizedLineLabelingCompatible sourceLabels targetLabels)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth) :
    ∀ᵐ output : Configuration d target.incidence.lineCount ∂volume,
      ∀ density : Configuration d source.incidence.lineCount → ℝ,
        geometricSignedOperator first sourceLabels hd positive tau density (iso.configurationEquiv d output) =
          geometricSignedOperator second targetLabels hd positive tau (density ∘ iso.configurationEquiv d) output := by
  filter_upwards [ae_geometricUnsignedOperator_iso iso first second sourceLabels targetLabels compatible hd positive tau]
    with output equal
  intro density
  unfold geometricSignedOperator
  rw [sign_eq iso, equal density]

/-- The genuine unsigned integral is natural AE in the actual target
root coordinates, with the source root transported by the exact root-line
map. The target boundary is the SAME source choice pulled through the
inverse actual link equivalence. ONE root conull set precedes ALL fA and
boundary choices; no finiteness or summability premise is supplied. -/
theorem ae_geometricUnsignedIntegral_iso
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
        geometricUnsignedIntegral first sourceLabels lowest hd positive tau fA boundary
            (iso.rootConfigurationMeasurableEquiv d root) =
          geometricUnsignedIntegral second targetLabels (iso.ellLo_eq ▸ lowest) hd positive tau fA
            (fun link => boundary (iso.incidenceIso.linkEquiv.symm link)) root := by
  haveI : SigmaFinite (volume : Measure (MoleculeRootConfiguration d target)) := Measure.pi.sigmaFinite _
  haveI : SigmaFinite (volume : Measure (MoleculeNonrootConfiguration d target)) := Measure.pi.sigmaFinite _
  let chart := moleculeConfigurationSplitMeasurableEquiv d target targetLabels
  have inversePreserving : MeasurePreserving chart.symm
      ((volume : Measure (MoleculeRootConfiguration d target)).prod
        (volume : Measure (MoleculeNonrootConfiguration d target)))
      (volume : Measure (Configuration d target.incidence.lineCount)) :=
    (measurePreserving_moleculeConfigurationSplitMeasurableEquiv d target targetLabels).symm
  have operators := ae_geometricUnsignedOperator_iso iso first second sourceLabels targetLabels compatible hd positive tau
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
    (geometricUnsignedOperator first sourceLabels hd positive tau sourceQ
      (assembleMoleculeConfiguration sourceLabels (iso.rootConfigurationMeasurableEquiv d root, nonroot)))
  let targetIntegrand := fun nonroot : MoleculeNonrootConfiguration d target => ENNReal.ofReal
    (geometricUnsignedOperator second targetLabels hd positive tau targetQ
      (assembleMoleculeConfiguration targetLabels (root, nonroot)))
  have sectionEq : (fun nonroot => sourceIntegrand (iso.nonrootConfigurationMeasurableEquiv d nonroot)) =ᵐ[volume]
      targetIntegrand := by
    filter_upwards [good] with nonroot equal
    have result := equal sourceQ
    rw [inputEq] at result
    change geometricUnsignedOperator first sourceLabels hd positive tau sourceQ
        (iso.configurationEquiv d ((moleculeConfigurationSplitMeasurableEquiv d target targetLabels).symm (root, nonroot))) =
      geometricUnsignedOperator second targetLabels hd positive tau targetQ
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

/-- The same original root has equivalent actual signed-section
integrability domains and equal signed marginals after the genuine nonroot
coordinate change. ONE root conull set precedes ALL fA/boundary choices.
The equality of totalized Bochner integrals does not assert those domains
are all roots. Empty root and nonroot carriers use the same product charts. -/
theorem ae_geometricSignedIntegral_iso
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
        let sourceQ := associatedInputQ lowest sourceLabels tau fA
          (AdmissibleInitialLinkFactor.ofBoundary first.deletion.source_wellFormed sourceLabels epsilon boundary)
        let targetBoundary := fun link => boundary (iso.incidenceIso.linkEquiv.symm link)
        let targetQ := associatedInputQ (iso.ellLo_eq ▸ lowest) targetLabels tau fA
          (AdmissibleInitialLinkFactor.ofBoundary second.deletion.source_wellFormed targetLabels epsilon targetBoundary)
        (Integrable (fun nonroot : MoleculeNonrootConfiguration d source =>
            geometricSignedOperator first sourceLabels hd positive tau sourceQ
              (assembleMoleculeConfiguration sourceLabels (iso.rootConfigurationMeasurableEquiv d root, nonroot))) ↔
          Integrable (fun nonroot : MoleculeNonrootConfiguration d target =>
            geometricSignedOperator second targetLabels hd positive tau targetQ
              (assembleMoleculeConfiguration targetLabels (root, nonroot)))) ∧
        geometricSignedIntegral first sourceLabels lowest hd positive tau fA boundary
            (iso.rootConfigurationMeasurableEquiv d root) =
          geometricSignedIntegral second targetLabels (iso.ellLo_eq ▸ lowest) hd positive tau fA targetBoundary root := by
  haveI : SigmaFinite (volume : Measure (MoleculeRootConfiguration d target)) := Measure.pi.sigmaFinite _
  haveI : SigmaFinite (volume : Measure (MoleculeNonrootConfiguration d target)) := Measure.pi.sigmaFinite _
  let chart := moleculeConfigurationSplitMeasurableEquiv d target targetLabels
  have inversePreserving : MeasurePreserving chart.symm
      ((volume : Measure (MoleculeRootConfiguration d target)).prod
        (volume : Measure (MoleculeNonrootConfiguration d target)))
      (volume : Measure (Configuration d target.incidence.lineCount)) :=
    (measurePreserving_moleculeConfigurationSplitMeasurableEquiv d target targetLabels).symm
  have operators := ae_geometricSignedOperator_iso iso first second sourceLabels targetLabels compatible hd positive tau
  have productGood := inversePreserving.quasiMeasurePreserving.ae operators
  filter_upwards [Measure.ae_ae_of_ae_prod productGood] with root good
  intro fA boundary
  let sourceQ := associatedInputQ lowest sourceLabels tau fA
    (AdmissibleInitialLinkFactor.ofBoundary first.deletion.source_wellFormed sourceLabels epsilon boundary)
  let targetQ := associatedInputQ (iso.ellLo_eq ▸ lowest) targetLabels tau fA
    (AdmissibleInitialLinkFactor.ofBoundary second.deletion.source_wellFormed targetLabels epsilon
      (fun link => boundary (iso.incidenceIso.linkEquiv.symm link)))
  have inputEq : sourceQ ∘ iso.configurationEquiv d = targetQ := by
    funext initial
    exact iso.associatedInputQ_ofBoundary_comp_configurationEquiv first.deletion.source_wellFormed
      second.deletion.source_wellFormed lowest sourceLabels targetLabels compatible tau epsilon fA boundary initial
  let sourceIntegrand := fun nonroot : MoleculeNonrootConfiguration d source =>
    geometricSignedOperator first sourceLabels hd positive tau sourceQ
      (assembleMoleculeConfiguration sourceLabels (iso.rootConfigurationMeasurableEquiv d root, nonroot))
  let targetIntegrand := fun nonroot : MoleculeNonrootConfiguration d target =>
    geometricSignedOperator second targetLabels hd positive tau targetQ
      (assembleMoleculeConfiguration targetLabels (root, nonroot))
  have sectionEq : (fun nonroot => sourceIntegrand (iso.nonrootConfigurationMeasurableEquiv d nonroot)) =ᵐ[volume]
      targetIntegrand := by
    filter_upwards [good] with nonroot equal
    have result := equal sourceQ
    rw [inputEq] at result
    change geometricSignedOperator first sourceLabels hd positive tau sourceQ
        (iso.configurationEquiv d ((moleculeConfigurationSplitMeasurableEquiv d target targetLabels).symm (root, nonroot))) =
      geometricSignedOperator second targetLabels hd positive tau targetQ
        ((moleculeConfigurationSplitMeasurableEquiv d target targetLabels).symm (root, nonroot)) at result
    rw [moleculeConfigurationSplitMeasurableEquiv_symm_apply,
      iso.configurationEquiv_assemble_of_compatible d sourceLabels targetLabels compatible] at result
    exact result
  constructor
  · exact (iso.integrable_comp_nonrootConfigurationMeasurableEquiv_iff d sourceIntegrand).symm.trans
      (integrable_congr sectionEq)
  · have integralEq : (∫ nonroot, sourceIntegrand nonroot) = ∫ nonroot, targetIntegrand nonroot := by
      calc
        _ = ∫ nonroot, sourceIntegrand (iso.nonrootConfigurationMeasurableEquiv d nonroot) :=
          (iso.integral_comp_nonrootConfigurationMeasurableEquiv d sourceIntegrand).symm
        _ = _ := integral_congr_ae sectionEq
    change associatedIntegralEpsilonFactor d source epsilon * (∫ nonroot, sourceIntegrand nonroot) =
      associatedIntegralEpsilonFactor d target epsilon * (∫ nonroot, targetIntegrand nonroot)
    rw [MoleculeDataIso.associatedIntegralEpsilonFactor_eq d iso epsilon, integralEq]

end
end Boltzmann.HardSphere.Definition323GeometricIntegralNaturality
