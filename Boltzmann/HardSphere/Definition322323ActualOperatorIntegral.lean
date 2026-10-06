module

public import Boltzmann.HardSphere.Section5OriginalUnsignedIntegralNaturality
public import Boltzmann.Molecule.DeletedClusterGraphIsomorphism

/-!
# Definitions 3.22--3.23 on the actual AllO replay

Locked source: arXiv:2408.07818v3, equations (3.8)--(3.13), page 33.
This interface uses the EXISTING selected AllO replay and its OWN named
original mixed reduction support. It does not assume that this replay has
already been identified with the geometric prescription of Definition 3.17.
That identification is a separate theorem, not an input flow certificate.

Every supported endpoint fiber is finite, including exceptional inputs, so
the actual indicator-weighted series converges for every real density and
every output. The ungated fiber is not asserted finite. The signed operator
has the original O-atom sign. Its marginal uses the literal input Q, all
original particle lines, birth clocks, shear, initial links and epsilon power.
The unsigned marginal is the existing ENNReal integral and may be infinite.

The real signed marginal below is a Bochner integral: its definition alone
asserts neither integrability nor finiteness of the nonnegative marginal.
Naturality includes equivalence of the actual section integrability domains
on ONE root conull set before ALL density and boundary choices; it does not
assert integrability at every fixed root or provide total certified dynamics.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Definition322323ActualOperatorIntegral
open Classical Boltzmann.Molecule MeasureTheory Set
open Section5OriginalAllOReplayNaturality Section5OriginalUnsignedOperatorNaturality
open Section5OriginalUnsignedIntegralNaturality
open scoped NNReal ENNReal
noncomputable section

/-- The literal named mixed support of (3.8), evaluated on the actual AllO
replay. Both the original molecule and its original particle names remain. -/
def actualReductionSupport {data : MoleculeData}
    (deleted : AllODeletedCMolecule data) (labels : NormalizedLineLabeling data.incidence)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth) :
    Set (Configuration d data.incidence.lineCount) :=
  {initial | ∃ actual : AssociatedTopologicalReduction data epsilon
    (originalAllOReplay deleted labels hd positive initial) tau.1,
    actual.lineParticleEquiv = labels}

private theorem actualReplay_zero {data : MoleculeData}
    (deleted : AllODeletedCMolecule data) (labels : NormalizedLineLabeling data.incidence)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (initial : Configuration d data.incidence.lineCount) :
    originalAllOReplay deleted labels hd positive initial 0 = initial := by
  funext particle
  unfold originalAllOReplay
  rw [ModifiedDynamicsRegularRealization.trajectory_zero]
  exact deleted.deletion.definition73PhysicalConfigurationMeasurableEquiv_apply initial particle

/-- Every actual supported fiber is finite, at EVERY physical output.
This is a subset of the proved actual physical predecessor set, not a
finiteness claim about the ungated selected-flow fiber. -/
theorem finite_actualSupportedFiber {data : MoleculeData}
    (deleted : AllODeletedCMolecule data) (labels : NormalizedLineLabeling data.incidence)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (output : Configuration d data.incidence.lineCount) :
    Set.Finite {initial | originalAllOReplay deleted labels hd positive initial
        (associatedTransportTime data tau.1) = output ∧
      initial ∈ actualReductionSupport deleted labels hd positive tau} := by
  apply (finite_associatedReduction_physicalQuery_predecessors (epsilon := epsilon) tau.1
    (associatedTransportTime data tau.1) ⟨zero_le, le_rfl⟩ output).subset
  rintro initial ⟨endpoint, actual, _named⟩
  exact ⟨originalAllOReplay deleted labels hd positive initial, actual,
    actualReplay_zero deleted labels hd positive initial, endpoint⟩

/-- The EXISTING actual unsigned operator series is summable for every
real density, with no caller-supplied summability or integrability certificate.
Taking the density to be its absolute value also gives absolute summability. -/
theorem summable_actualSupportedFiber {data : MoleculeData}
    (deleted : AllODeletedCMolecule data) (labels : NormalizedLineLabeling data.incidence)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (density : Configuration d data.incidence.lineCount → ℝ)
    (output : Configuration d data.incidence.lineCount) :
    Summable (fun initial : {initial // originalAllOReplay deleted labels hd positive initial
        (associatedTransportTime data tau.1) = output} =>
      (actualReductionSupport deleted labels hd positive tau).indicator density initial.1) := by
  apply summable_of_hasFiniteSupport
  apply Set.Finite.of_injOn (f := fun initial => initial.1) ?_
    Subtype.val_injective.injOn (finite_actualSupportedFiber deleted labels hd positive tau output)
  intro initial nonzero
  refine ⟨initial.property, ?_⟩
  by_contra absent
  exact nonzero (indicator_of_notMem absent density)

/-- Equation (3.10)'s signed operator on the same actual AllO raw fibers. -/
def actualSignedOperator {data : MoleculeData}
    (deleted : AllODeletedCMolecule data) (labels : NormalizedLineLabeling data.incidence)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (density : Configuration d data.incidence.lineCount → ℝ)
    (output : Configuration d data.incidence.lineCount) : ℝ :=
  overlapAtomSign data * originalUnsignedOperator deleted labels hd positive tau density output

/-- The literal signed formula, with exactly the original time, O-atom
parity and mixed reduction indicator on the unchanged raw preimage carrier. -/
theorem actualSignedOperator_eq_sign_mul_tsum {data : MoleculeData}
    (deleted : AllODeletedCMolecule data) (labels : NormalizedLineLabeling data.incidence)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (density : Configuration d data.incidence.lineCount → ℝ)
    (output : Configuration d data.incidence.lineCount) :
    actualSignedOperator deleted labels hd positive tau density output =
      (-1 : ℝ) ^ data.incidence.overlapAtomNumber *
        ∑' initial : {initial // originalAllOReplay deleted labels hd positive initial
            (associatedTransportTime data tau.1) = output},
          (actualReductionSupport deleted labels hd positive tau).indicator density initial.1 := rfl

private theorem sign_eq {source target : MoleculeData} (iso : MoleculeDataIso source target) :
    overlapAtomSign source = overlapAtomSign target := by
  unfold overlapAtomSign RawIncidence.overlapAtomNumber
  rw [← source.incidence.deletedClusterGraph_edge_card_eq_overlapAtoms_card,
    ← target.incidence.deletedClusterGraph_edge_card_eq_overlapAtoms_card]
  rw [Fintype.card_congr iso.incidenceIso.oAtomEquiv]

/-- ONE original output conull set precedes ALL real densities. The signed
operator uses the already-proved supported raw-fiber naturality, not an
assumption that selected trajectories agree at all exceptional inputs. -/
theorem ae_actualSignedOperator_iso
    {source target : MoleculeData} (iso : MoleculeDataIso source target)
    (first : AllODeletedCMolecule source) (second : AllODeletedCMolecule target)
    (sourceLabels : NormalizedLineLabeling source.incidence)
    (targetLabels : NormalizedLineLabeling target.incidence)
    (compatible : iso.NormalizedLineLabelingCompatible sourceLabels targetLabels)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth) :
    ∀ᵐ output : Configuration d target.incidence.lineCount ∂volume,
      ∀ density : Configuration d source.incidence.lineCount → ℝ,
        actualSignedOperator first sourceLabels hd positive tau density (iso.configurationEquiv d output) =
          actualSignedOperator second targetLabels hd positive tau (density ∘ iso.configurationEquiv d) output := by
  filter_upwards [ae_originalUnsignedOperator_iso iso first second sourceLabels targetLabels compatible hd positive tau]
    with output equal
  intro density
  unfold actualSignedOperator
  rw [sign_eq iso, equal density]

/-- The real signed equation-(3.11) marginal, using the literal complete
equation-(3.13) input. Its Bochner definition does not assert integrability;
at roots outside the integrability domain Lean's integral is totalized. -/
def actualSignedIntegral {data : MoleculeData}
    (deleted : AllODeletedCMolecule data) (labels : NormalizedLineLabeling data.incidence)
    (lowest : 1 ≤ data.layers.bounds.ellLo)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (fA : ApproximateOneParticleDensity d)
    (boundary : data.incidence.Link → InitialLinkBoundaryConvention)
    (root : MoleculeRootConfiguration d data) : ℝ :=
  associatedIntegralEpsilonFactor d data epsilon *
    ∫ nonroot : MoleculeNonrootConfiguration d data,
      actualSignedOperator deleted labels hd positive tau
        (associatedInputQ lowest labels tau fA
          (AdmissibleInitialLinkFactor.ofBoundary deleted.deletion.source_wellFormed labels epsilon boundary))
        (assembleMoleculeConfiguration labels (root, nonroot))

/-- Equation (3.11), with the original parity and SAME actual unsigned
operator exposed. The Q is signed here; the absolute Q belongs to (3.12). -/
theorem actualSignedIntegral_eq {data : MoleculeData}
    (deleted : AllODeletedCMolecule data) (labels : NormalizedLineLabeling data.incidence)
    (lowest : 1 ≤ data.layers.bounds.ellLo)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (fA : ApproximateOneParticleDensity d)
    (boundary : data.incidence.Link → InitialLinkBoundaryConvention)
    (root : MoleculeRootConfiguration d data) :
    actualSignedIntegral deleted labels lowest hd positive tau fA boundary root =
      associatedIntegralEpsilonFactor d data epsilon *
        ∫ nonroot : MoleculeNonrootConfiguration d data,
          (-1 : ℝ) ^ data.incidence.overlapAtomNumber *
            originalUnsignedOperator deleted labels hd positive tau
              (associatedInputQ lowest labels tau fA
                (AdmissibleInitialLinkFactor.ofBoundary deleted.deletion.source_wellFormed labels epsilon boundary))
              (assembleMoleculeConfiguration labels (root, nonroot)) := rfl

/-- The exact equation-(3.12) nonnegative marginal is the EXISTING actual
unsigned integral, without conversion to a real number or a finiteness claim. -/
theorem originalUnsignedIntegral_eq {data : MoleculeData}
    (deleted : AllODeletedCMolecule data) (labels : NormalizedLineLabeling data.incidence)
    (lowest : 1 ≤ data.layers.bounds.ellLo)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (fA : ApproximateOneParticleDensity d)
    (boundary : data.incidence.Link → InitialLinkBoundaryConvention)
    (root : MoleculeRootConfiguration d data) :
    originalUnsignedIntegral deleted labels lowest hd positive tau fA boundary root =
      ENNReal.ofReal (associatedIntegralEpsilonFactor d data epsilon) *
        ∫⁻ nonroot : MoleculeNonrootConfiguration d data, ENNReal.ofReal
          (originalUnsignedOperator deleted labels hd positive tau
            (fun initial => |associatedInputQ lowest labels tau fA
              (AdmissibleInitialLinkFactor.ofBoundary deleted.deletion.source_wellFormed labels epsilon boundary) initial|)
            (assembleMoleculeConfiguration labels (root, nonroot))) := rfl

/-- The same original root has equivalent actual signed-section
integrability domains and equal signed marginals after the genuine nonroot
coordinate change. ONE root conull set precedes ALL fA/boundary choices.
The equality of totalized Bochner integrals does not assert those domains
are all roots. Empty root and nonroot carriers use the same product charts. -/
theorem ae_actualSignedIntegral_iso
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
            actualSignedOperator first sourceLabels hd positive tau sourceQ
              (assembleMoleculeConfiguration sourceLabels (iso.rootConfigurationMeasurableEquiv d root, nonroot))) ↔
          Integrable (fun nonroot : MoleculeNonrootConfiguration d target =>
            actualSignedOperator second targetLabels hd positive tau targetQ
              (assembleMoleculeConfiguration targetLabels (root, nonroot)))) ∧
        actualSignedIntegral first sourceLabels lowest hd positive tau fA boundary
            (iso.rootConfigurationMeasurableEquiv d root) =
          actualSignedIntegral second targetLabels (iso.ellLo_eq ▸ lowest) hd positive tau fA targetBoundary root := by
  haveI : SigmaFinite (volume : Measure (MoleculeRootConfiguration d target)) := Measure.pi.sigmaFinite _
  haveI : SigmaFinite (volume : Measure (MoleculeNonrootConfiguration d target)) := Measure.pi.sigmaFinite _
  let chart := moleculeConfigurationSplitMeasurableEquiv d target targetLabels
  have inversePreserving : MeasurePreserving chart.symm
      ((volume : Measure (MoleculeRootConfiguration d target)).prod
        (volume : Measure (MoleculeNonrootConfiguration d target)))
      (volume : Measure (Configuration d target.incidence.lineCount)) :=
    (measurePreserving_moleculeConfigurationSplitMeasurableEquiv d target targetLabels).symm
  have operators := ae_actualSignedOperator_iso iso first second sourceLabels targetLabels compatible hd positive tau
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
    actualSignedOperator first sourceLabels hd positive tau sourceQ
      (assembleMoleculeConfiguration sourceLabels (iso.rootConfigurationMeasurableEquiv d root, nonroot))
  let targetIntegrand := fun nonroot : MoleculeNonrootConfiguration d target =>
    actualSignedOperator second targetLabels hd positive tau targetQ
      (assembleMoleculeConfiguration targetLabels (root, nonroot))
  have sectionEq : (fun nonroot => sourceIntegrand (iso.nonrootConfigurationMeasurableEquiv d nonroot)) =ᵐ[volume]
      targetIntegrand := by
    filter_upwards [good] with nonroot equal
    have result := equal sourceQ
    rw [inputEq] at result
    change actualSignedOperator first sourceLabels hd positive tau sourceQ
        (iso.configurationEquiv d ((moleculeConfigurationSplitMeasurableEquiv d target targetLabels).symm (root, nonroot))) =
      actualSignedOperator second targetLabels hd positive tau targetQ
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
end Boltzmann.HardSphere.Definition322323ActualOperatorIntegral
