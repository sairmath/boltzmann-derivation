module

public import Boltzmann.HardSphere.Section5MarkedActualNativePaperBound
public import Boltzmann.HardSphere.Section5ActualMarkedOrbitIntegrable
public import Boltzmann.HardSphere.Section5PaperNativeDataIso
public import Boltzmann.HardSphere.Section5MarkedPaperStepHistory
public import Boltzmann.HardSphere.Section5MarkedCoordinateRelabeling

/-!
# The original marked class average is bounded by its native PAPER step

Each original signed permutation term is bounded on its actual sorted
`none` presentation. The old native PAPER data-isomorphism theorem reads
this unsigned bound on the chosen marked molecule, with its own deletion
and containing sector. Coherence transports the original joint cumulant
input. Thus every signed term has the same unsigned upper bound; the
complete original permutation sum and factorial give coefficient one.

The signed terms themselves are never identified. Input L1 supplies the
genuine native nonroot comparison. The conclusion is the weighted
`markedPaperStepKernel` used by the full-source PAPER history, rather than
the unweighted geometric source recursion.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Statistical
open Definition317ActualGeometricDynamics
open Definition514MarkedExactFAtRootIso
open scoped BigOperators NNReal
noncomputable section

section Native

variable {d N K ell : ℕ} (first second : Definition57OneLayerMolecule ell)
  (firstDeleted : AllODeletedCMolecule first.molecule.data)
  (secondDeleted : AllODeletedCMolecule second.molecule.data)
  (firstBounds : ∀ line, first.molecule.labels line ∈ Finset.Icc 1 N)
  (secondBounds : ∀ line, second.molecule.labels line ∈ Finset.Icc 1 K)
  (iso : MoleculeDataIso first.molecule.data second.molecule.data)
  (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (Lambda Gamma : ℕ)
  (tau : PositiveLayerWidth)
  (firstIndex : Definition57ExactPaperOAtomIndexing first)
  (secondIndex : Definition57ExactPaperOAtomIndexing second)

private def paperOperator (M : Definition57OneLayerMolecule ell)
    (deleted : AllODeletedCMolecule M.molecule.data) {P : ℕ}
    (bounds : ∀ line, M.molecule.labels line ∈ Finset.Icc 1 P)
    (index : Definition57ExactPaperOAtomIndexing M)
    (input : Configuration d M.molecule.data.incidence.lineCount → ℝ) :=
  phaseFiberSumReal (fun initial => geometricTrajectory deleted Identity.equivFin hd positive tau initial tau.1)
    (fun initial => canonicalNativePaperWeight M deleted bounds hd positive Lambda Gamma tau index initial * input initial)

private theorem ae_paperOperator_dataIso :
    ∀ᵐ output : Configuration d second.molecule.data.incidence.lineCount ∂volume,
      ∀ input : Configuration d first.molecule.data.incidence.lineCount → ℝ,
        paperOperator hd positive Lambda Gamma tau first firstDeleted firstBounds firstIndex input
            (iso.configurationEquiv d output) =
          paperOperator hd positive Lambda Gamma tau second secondDeleted secondBounds secondIndex
            (fun initial => input (iso.configurationEquiv d initial)) output := by
  let firstWeight := fun initial => canonicalNativePaperWeight first firstDeleted firstBounds
    hd positive Lambda Gamma tau firstIndex (iso.configurationEquiv d initial)
  let secondWeight := canonicalNativePaperWeight second secondDeleted secondBounds hd positive Lambda Gamma tau secondIndex
  let flow := fun initial => geometricTrajectory secondDeleted Identity.equivFin hd positive tau initial tau.1
  have weights : firstWeight =ᵐ[volume] secondWeight :=
    ae_canonicalNativePaperWeight_dataIso firstDeleted secondDeleted firstBounds secondBounds iso
      hd positive Lambda Gamma tau firstIndex secondIndex
  have badNull : volume (flow '' {initial | firstWeight initial ≠ secondWeight initial}) = 0 :=
    volume_image_alexanderModifiedFlow_of_null hd positive
      (allOGeometricGoverning secondDeleted Identity.equivFin tau) tau.1 (ae_iff.mp weights)
  filter_upwards [ae_nativeGeometricRawOperator_iso iso firstDeleted secondDeleted hd positive tau,
    measure_eq_zero_iff_ae_notMem.mp badNull] with output raw avoids
  intro input
  refine (raw _).trans ?_
  apply tsum_congr
  intro initial
  have same : firstWeight initial.1 = secondWeight initial.1 := by
    by_contra different
    exact avoids ⟨initial.1, different, initial.2⟩
  exact congrArg (fun weight => weight * input (iso.configurationEquiv d initial.1)) same

private theorem ae_paperRoot_dataIso
    (input : Configuration d first.molecule.data.incidence.lineCount → ℝ) :
    ∀ᵐ root : MoleculeRootConfiguration d second.molecule.data ∂volume,
      associatedIntegralEpsilonFactor d first.molecule.data epsilon *
          (∫ nonroot : MoleculeNonrootConfiguration d first.molecule.data,
            paperOperator hd positive Lambda Gamma tau first firstDeleted firstBounds firstIndex input
              (assembleMoleculeConfiguration Identity.equivFin
                (iso.rootConfigurationMeasurableEquiv d root, nonroot))) =
        associatedIntegralEpsilonFactor d second.molecule.data epsilon *
          ∫ nonroot : MoleculeNonrootConfiguration d second.molecule.data,
            paperOperator hd positive Lambda Gamma tau second secondDeleted secondBounds secondIndex
              (fun initial => input (iso.configurationEquiv d initial))
              (assembleMoleculeConfiguration Identity.equivFin (root, nonroot)) := by
  haveI : SigmaFinite (volume : Measure (MoleculeRootConfiguration d second.molecule.data)) := Measure.pi.sigmaFinite _
  haveI : SigmaFinite (volume : Measure (MoleculeNonrootConfiguration d second.molecule.data)) := Measure.pi.sigmaFinite _
  let firstOperator := paperOperator hd positive Lambda Gamma tau first firstDeleted firstBounds firstIndex input
  let secondOperator := paperOperator hd positive Lambda Gamma tau second secondDeleted secondBounds secondIndex
    (fun initial => input (iso.configurationEquiv d initial))
  have native : (fun output => firstOperator (iso.configurationEquiv d output)) =ᵐ[volume] secondOperator := by
    filter_upwards [ae_paperOperator_dataIso first second firstDeleted secondDeleted firstBounds secondBounds
      iso hd positive Lambda Gamma tau firstIndex secondIndex] with output same
    exact same input
  let chart := moleculeConfigurationSplitMeasurableEquiv d second.molecule.data Identity.equivFin
  have joint := ((measurePreserving_moleculeConfigurationSplitMeasurableEquiv d second.molecule.data
    Identity.equivFin).symm chart).quasiMeasurePreserving.ae native
  filter_upwards [Measure.ae_ae_of_ae_prod joint] with root same
  let firstIntegrand := fun nonroot : MoleculeNonrootConfiguration d first.molecule.data =>
    firstOperator (assembleMoleculeConfiguration Identity.equivFin
      (iso.rootConfigurationMeasurableEquiv d root, nonroot))
  let secondIntegrand := fun nonroot : MoleculeNonrootConfiguration d second.molecule.data =>
    secondOperator (assembleMoleculeConfiguration Identity.equivFin (root, nonroot))
  have sections : (fun nonroot => firstIntegrand (iso.nonrootConfigurationMeasurableEquiv d nonroot)) =ᵐ[volume]
      secondIntegrand := by
    filter_upwards [same] with nonroot equal
    change firstOperator (iso.configurationEquiv d (chart.symm (root, nonroot))) =
      secondOperator (chart.symm (root, nonroot)) at equal
    have assemble : iso.configurationEquiv d (assembleMoleculeConfiguration Identity.equivFin (root, nonroot)) =
        assembleMoleculeConfiguration Identity.equivFin
          (iso.rootConfigurationMeasurableEquiv d root, iso.nonrootConfigurationMeasurableEquiv d nonroot) :=
      iso.configurationEquiv_assemble_canonical_target d root nonroot
    rw [moleculeConfigurationSplitMeasurableEquiv_symm_apply, assemble] at equal
    exact equal
  have integrals : (∫ nonroot, firstIntegrand nonroot) = ∫ nonroot, secondIntegrand nonroot :=
    (iso.integral_comp_nonrootConfigurationMeasurableEquiv d firstIntegrand).symm.trans
      (integral_congr_ae sections)
  change associatedIntegralEpsilonFactor d first.molecule.data epsilon * (∫ nonroot, firstIntegrand nonroot) =
    associatedIntegralEpsilonFactor d second.molecule.data epsilon * (∫ nonroot, secondIntegrand nonroot)
  rw [iso.associatedIntegralEpsilonFactor_eq d epsilon, integrals]

end Native

variable {parameters : Definition57Parameters} {ell N : ℕ} {Q : Finset ℕ}
  (marked : Definition514MarkedExactFAtRoot parameters ell Q)
  (deleted : AllODeletedCMolecule marked.molecule.1.data)
  (bounds : ∀ line, marked.molecule.1.labels line ∈ Finset.Icc 1 N)

private abbrev oneLayer := definition514MarkedOneLayerMolecule marked
private abbrev index := definition57ExactPaperOAtomIndexing_of_forest (oneLayer marked) marked.molecule.2.1.2.2.2.2.2
private abbrev normal := definition514QNormalizedMarkedExactFAtRoot marked
private abbrev orbit (permutation : NonrootLinePermutation (normal marked).molecule.1) :=
  definition514MarkedRelabelByNonrootPermutation (normal marked) permutation

private def orbitIso (permutation : NonrootLinePermutation (normal marked).molecule.1) :
    Definition514MarkedExactFAtRootIso marked (orbit marked permutation) :=
  (definition514QNormalizationMarkedIso marked).trans
    (definition514MarkedRelabelByNonrootPermutationIso (normal marked) permutation)

variable (qualified : Definition514RootDescendsIntoLabels marked.molecule.1 marked.previousLabels)
  (two : 2 ≤ parameters.Lambda)
  {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
  (fA : PhasePoint d → ℝ) (cumulant : Definition514RelabelingCoherentCumulant d)

private theorem input_absolute
    (initial : Configuration d marked.molecule.1.data.incidence.lineCount) :
    |definition514MarkedEquation542Input d marked fA (cumulant.value marked.previousLabels) initial| =
      definition514MarkedEquation542Input d marked (fun point => |fA point|)
        (fun root => |cumulant.value marked.previousLabels root|) initial := by
  unfold definition514MarkedEquation542Input
  rw [abs_mul, Finset.abs_prod]
  congr 1
  apply Finset.prod_congr rfl
  intro line _
  split_ifs <;> simp only [abs_one]

private theorem orbit_input
    (permutation : NonrootLinePermutation (normal marked).molecule.1)
    (initial : Configuration d marked.molecule.1.data.incidence.lineCount) :
    definition514MarkedEquation542Input d (orbit marked permutation) fA
        (cumulant.value (orbit marked permutation).previousLabels) initial =
      definition514MarkedEquation542Input d marked fA (cumulant.value marked.previousLabels) initial := by
  let renamed := orbit marked permutation
  have sameLines : renamed.molecule.1.labels.linesLabeledBy renamed.previousLabels =
      marked.molecule.1.labels.linesLabeledBy marked.previousLabels := by
    ext line
    exact (renamed.molecule.1.labels.mem_linesLabeledBy renamed.previousLabels line).trans
      (((orbitIso marked permutation).previous_mem_map line).trans
        (marked.molecule.1.labels.mem_linesLabeledBy marked.previousLabels line).symm)
  let names := Section5MarkedCoordinateRelabeling.previousLabelEquiv marked.molecule.1 renamed.molecule.1.labels
    marked.previousLabels renamed.previousLabels marked.previousLabels_subset renamed.previousLabels_subset sameLines
  let read := Section5MarkedCoordinateRelabeling.previousConfiguration marked.molecule.1 renamed.molecule.1.labels
    marked.previousLabels renamed.previousLabels marked.previousLabels_subset renamed.previousLabels_subset sameLines (d := d)
  have prior : cumulant.value renamed.previousLabels = cumulant.value marked.previousLabels ∘ read := by
    funext root
    exact cumulant.natural names root
  have inputs := Section5MarkedCoordinateRelabeling.sourceInput_relabel marked.molecule.1 renamed.molecule.1.labels
    marked.previousLabels renamed.previousLabels marked.previousLabels_subset renamed.previousLabels_subset sameLines
    fA (cumulant.value marked.previousLabels)
  change Section5GeometricCSourceWeight.sourceInput
      (Section5MarkedCoordinateRelabeling.relabel marked.molecule.1 renamed.molecule.1.labels)
      renamed.previousLabels renamed.previousLabels_subset fA (cumulant.value marked.previousLabels ∘ read) = _ at inputs
  rw [← prior] at inputs
  exact congrFun inputs initial

private theorem orbit_root
    (permutation : NonrootLinePermutation (normal marked).molecule.1)
    (root : Definition514RootLabelConfiguration d Q) :
    definition514RootConfigurationOfLabels d (orbit marked permutation) root =
      definition514RootConfigurationOfLabels d marked root := by
  funext line
  apply congrArg root
  apply Subtype.ext
  exact (orbitIso marked permutation).moleculeIso.rootLabel_map line.1 line.2

private abbrev presentation
    (supported : marked.molecule.1.data.IsFull ∧ marked.molecule.1.data.incidence.linkCount = 0)
    (permutation : NonrootLinePermutation (normal marked).molecule.1) :=
  actualMarkedRepresentativeOrbitPresentation marked qualified two supported permutation

private def signedTerm
    (supported : marked.molecule.1.data.IsFull ∧ marked.molecule.1.data.incidence.linkCount = 0)
    (permutation : NonrootLinePermutation (normal marked).molecule.1)
    (root : Definition514RootLabelConfiguration d Q) : ℝ :=
  let presented := presentation marked qualified two supported permutation
  let split := actualRealizedPairSplit two presented.pair
  let roots := actualRealizedPairSplit_hasPaperRoots two presented.pair
  associatedIntegralEpsilonFactor d presented.markedNone.molecule.1.data epsilon *
    ∫ nonroot : MoleculeNonrootConfiguration d presented.markedNone.molecule.1.data,
      markedActualNativeLocalOperator split presented.small presented.markedNone.previousLabels roots hd positive tau none
        (definition514MarkedEquation542Input d presented.markedNone fA
          (presented.pullbackCumulant d (cumulant.value (orbit marked permutation).previousLabels)))
        (assembleMoleculeConfiguration Identity.equivFin
          ((presented.noneIso.dataIso.rootConfigurationMeasurableEquiv d).symm
            (definition514RootConfigurationOfLabels d (orbit marked permutation) root), nonroot))

private def paperStep (root : Definition514RootLabelConfiguration d Q) : ℝ :=
  ∫ nonroot : MoleculeNonrootConfiguration d marked.molecule.1.data,
    markedPaperStepKernel marked deleted bounds hd positive tau (fun point => |fA point|)
      (fun previous => |cumulant.value marked.previousLabels previous|) root nonroot

private theorem paperStep_read (root : Definition514RootLabelConfiguration d Q) :
    paperStep marked deleted bounds hd positive tau fA cumulant root =
      associatedIntegralEpsilonFactor d marked.molecule.1.data epsilon *
        ∫ nonroot : MoleculeNonrootConfiguration d marked.molecule.1.data,
          paperOperator hd positive parameters.Lambda parameters.Gamma tau
            (oneLayer marked) deleted bounds (index marked)
            (fun initial => |definition514MarkedEquation542Input d marked fA
              (cumulant.value marked.previousLabels) initial|)
            (assembleMoleculeConfiguration Identity.equivFin
              (definition514RootConfigurationOfLabels d marked root, nonroot)) := by
  unfold paperStep markedPaperStepKernel
  simp_rw [← input_absolute marked fA cumulant]
  exact integral_const_mul _ _

private theorem paperStep_nonnegative (root : Definition514RootLabelConfiguration d Q) :
    0 ≤ paperStep marked deleted bounds hd positive tau fA cumulant root := by
  rw [paperStep_read marked deleted bounds hd positive tau fA cumulant root]
  apply mul_nonneg (associatedIntegralEpsilonFactor_pos positive).le
  apply integral_nonneg
  intro nonroot
  apply tsum_nonneg
  intro initial
  apply mul_nonneg _ (abs_nonneg _)
  let point := (canonicalProductCoordinates (oneLayer marked) bounds d).symm (initial.1, 0)
  let boundary := definition57ExactCanonicalCarrierBoundary_of_labels (oneLayer marked) deleted bounds
    marked.molecule.1.labels.injective
  change 0 ≤ clusterSupportIndicator (oneLayer marked) boundary hd positive parameters.Lambda parameters.Gamma tau.1 point *
    definition57PropositionIndicator (paperOrderedContactEvent (oneLayer marked) boundary hd positive
      parameters.Lambda parameters.Gamma tau.1 (index marked) point)
  apply mul_nonneg
  · unfold clusterSupportIndicator
    apply Finset.prod_nonneg
    intro cluster _
    split_ifs <;> norm_num
  · unfold definition57PropositionIndicator
    split_ifs <;> norm_num

private theorem ae_signedTerm_bound
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
    (factorL1 : Integrable fA) (previousL1 : Integrable (cumulant.value marked.previousLabels))
    (supported : marked.molecule.1.data.IsFull ∧ marked.molecule.1.data.incidence.linkCount = 0)
    (permutation : NonrootLinePermutation (normal marked).molecule.1) :
    ∀ᵐ root : Definition514RootLabelConfiguration d Q ∂volume,
      |signedTerm marked qualified two hd positive tau fA cumulant supported permutation root| ≤
        paperStep marked deleted bounds hd positive tau fA cumulant root := by
  let presented := presentation marked qualified two supported permutation
  let split := actualRealizedPairSplit two presented.pair
  let roots := actualRealizedPairSplit_hasPaperRoots two presented.pair
  let actualM := definition514ActualComponentOneLayerMolecule
    ((canonicalSourceSplit split).retainedOwnerMolecule presented.small) presented.markedNone.previousLabels none
  let actualIndex := definition57ExactPaperOAtomIndexing_of_forest actualM
    ((definition514ActualComponentRestriction ((canonicalSourceSplit split).retainedOwnerMolecule presented.small)
      presented.markedNone.previousLabels none).deletedClusterGraph_isForest_of_source
        ((canonicalSourceSplit split).retainedOwnerMolecule presented.small).2.1.2.2.2.2.2)
  let iso : MoleculeDataIso (oneLayer marked).molecule.data actualM.molecule.data := presented.noneIso.dataIso
  let originalInput := definition514MarkedEquation542Input d marked fA (cumulant.value marked.previousLabels)
  let actualInput := definition514MarkedEquation542Input d presented.markedNone fA
    (presented.pullbackCumulant d (cumulant.value (orbit marked permutation).previousLabels))
  have inputRead : actualInput = fun initial => originalInput (iso.configurationEquiv d initial) := by
    funext initial
    exact (presented.input_readback d fA (cumulant.value (orbit marked permutation).previousLabels) initial).trans
      (orbit_input marked fA cumulant permutation _)
  have inputL1 : Integrable actualInput := by
    rw [inputRead]
    exact (moleculeDataIso_configurationEquiv_measurePreserving iso d).integrable_comp_of_integrable
      (definition514MarkedEquation542Input_integrable marked factorL1 previousL1)
  have bounded := ae_abs_markedActualNativeNone_integral_le_paper split presented.small
    presented.markedNone.previousLabels roots hd positive tau f0 finite actualInput inputL1
  have transported := ae_paperRoot_dataIso (oneLayer marked) actualM deleted
    (markedActualDeletion split presented.small presented.markedNone.previousLabels roots none) bounds
    (markedActualComponentBounds split presented.small presented.markedNone.previousLabels roots none)
    iso hd positive parameters.Lambda parameters.Gamma tau (index marked) actualIndex
    (fun initial => |originalInput initial|)
  let rootMap := iso.rootConfigurationMeasurableEquiv d
  have preserving := ((iso.measurePreserving_rootConfigurationMeasurableEquiv d).symm rootMap).comp
    (definition514RootConfigurationOfLabels_measurePreserving marked d)
  filter_upwards [preserving.quasiMeasurePreserving.ae bounded,
    preserving.quasiMeasurePreserving.ae transported] with root bound same
  unfold signedTerm
  rw [orbit_root marked permutation root]
  rw [paperStep_read marked deleted bounds hd positive tau fA cumulant root]
  change |associatedIntegralEpsilonFactor d actualM.molecule.data epsilon *
    ∫ nonroot : MoleculeNonrootConfiguration d actualM.molecule.data,
      markedActualNativeLocalOperator split presented.small presented.markedNone.previousLabels roots hd positive tau none
        actualInput (assembleMoleculeConfiguration Identity.equivFin
          (rootMap.symm (definition514RootConfigurationOfLabels d marked root), nonroot))| ≤ _
  refine bound.trans_eq ?_
  dsimp only [Function.comp_apply] at same
  rw [MeasurableEquiv.apply_symm_apply] at same
  rw [inputRead]
  exact same.symm

/-- The complete original signed marked orbit is bounded on the SAME
literal root measure by the actual native PAPER step used by the full
source history. Only its unsigned upper bounds are identical across the
original permutations; their original factorial gives coefficient one. -/
theorem ae_abs_actualMarkedRepresentativeOrbitScalar_le_paperStep
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
    (factorL1 : Integrable fA) (previousL1 : Integrable (cumulant.value marked.previousLabels)) :
    ∀ᵐ root : Definition514RootLabelConfiguration d Q ∂volume,
      |actualMarkedRepresentativeOrbitScalar marked qualified two hd positive tau fA cumulant root| ≤
        ∫ nonroot : MoleculeNonrootConfiguration d marked.molecule.1.data,
          markedPaperStepKernel marked deleted bounds hd positive tau (fun point => |fA point|)
            (fun previous => |cumulant.value marked.previousLabels previous|) root nonroot := by
  by_cases supported : marked.molecule.1.data.IsFull ∧ marked.molecule.1.data.incidence.linkCount = 0
  · have all := ae_all_iff.mpr (fun permutation : NonrootLinePermutation (normal marked).molecule.1 =>
      ae_signedTerm_bound marked deleted bounds qualified two hd positive tau fA cumulant
        f0 finite factorL1 previousL1 supported permutation)
    filter_upwards [all] with root bounded
    change |actualMarkedRepresentativeOrbitScalar marked qualified two hd positive tau fA cumulant root| ≤
      paperStep marked deleted bounds hd positive tau fA cumulant root
    unfold actualMarkedRepresentativeOrbitScalar
    rw [dite_eq_left supported]
    change |(∑ permutation : NonrootLinePermutation (normal marked).molecule.1,
      signedTerm marked qualified two hd positive tau fA cumulant supported permutation root) /
        (marked.molecule.1.data.layers.nonrootLineNumber.factorial : ℝ)| ≤ _
    rw [abs_div, show |(marked.molecule.1.data.layers.nonrootLineNumber.factorial : ℝ)| =
      (marked.molecule.1.data.layers.nonrootLineNumber.factorial : ℝ) from abs_of_nonneg (Nat.cast_nonneg _)]
    have denominator : (0 : ℝ) < marked.molecule.1.data.layers.nonrootLineNumber.factorial :=
      Nat.cast_pos.mpr (Nat.factorial_pos _)
    apply (div_le_iff₀ denominator).mpr
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    have total := Finset.sum_le_sum (fun permutation (_ : permutation ∈ Finset.univ) => bounded permutation)
    have sameCount : (normal marked).molecule.1.data.layers.nonrootLineNumber =
        marked.molecule.1.data.layers.nonrootLineNumber :=
      (definition514QNormalizationMarkedIso marked).moleculeIso.dataIso.nonrootLineNumber_eq
    simpa only [Finset.sum_const, Finset.card_univ, NonrootLinePermutation.card, sameCount,
      nsmul_eq_mul, mul_comm]
      using total
  · filter_upwards [] with root
    rw [actualMarkedRepresentativeOrbitScalar, dite_eq_right supported, abs_zero]
    exact paperStep_nonnegative marked deleted bounds hd positive tau fA cumulant root

include qualified in
/-- Read an ORIGINAL eligible AnyRoot marked class on a chosen qualified
representative, then apply the proved native PAPER bound. The choice is
the one used by the original source section; no class or orbit is removed. -/
theorem ae_abs_actualEligibleMarkedClassOrbitScalar_le_paperStep
    (retained : {class_ : Definition514AnyRootMarkedExactFClass parameters ell //
      definition514AnyRootMarkedExactFClassRootLabels parameters ell class_ = Q ∧
        Definition514Equation561RetainedClassEligible parameters ell class_})
    (sameClass : definition514AnyRootMarkedExactFClass parameters ell ⟨Q, marked⟩ = retained.1)
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
    (factorL1 : Integrable fA) (previousL1 : Integrable (cumulant.value marked.previousLabels)) :
    ∀ᵐ root : Definition514RootLabelConfiguration d Q ∂volume,
      |actualEligibleMarkedClassOrbitScalar retained two hd positive tau fA cumulant root| ≤
        ∫ nonroot : MoleculeNonrootConfiguration d marked.molecule.1.data,
          markedPaperStepKernel marked deleted bounds hd positive tau (fun point => |fA point|)
            (fun previous => |cumulant.value marked.previousLabels previous|) root nonroot := by
  filter_upwards [ae_actualEligibleMarkedClassOrbitScalar_readback retained marked sameClass qualified two
    hd positive tau fA cumulant,
    ae_abs_actualMarkedRepresentativeOrbitScalar_le_paperStep marked deleted bounds qualified two
      hd positive tau fA cumulant f0 finite factorL1 previousL1] with root same bound
  rw [same]
  exact bound

end
end Boltzmann.HardSphere.Section5ActualAE.Topological

namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open MeasureTheory Boltzmann.Molecule
open Definition317ActualGeometricDynamics
open scoped NNReal
noncomputable section

/-- The existing complete PAPER root-integral covariance, reused by the
actual error class's coherent ALL-H row before expanding lower sources.
It compares the totalized original integrals and requires no output L1. -/
theorem ae_nativePaperRootIntegral_dataIso
    {d N K ell : ℕ} (first second : Definition57OneLayerMolecule ell)
    (firstDeleted : AllODeletedCMolecule first.molecule.data)
    (secondDeleted : AllODeletedCMolecule second.molecule.data)
    (firstBounds : ∀ line, first.molecule.labels line ∈ Finset.Icc 1 N)
    (secondBounds : ∀ line, second.molecule.labels line ∈ Finset.Icc 1 K)
    (iso : MoleculeDataIso first.molecule.data second.molecule.data)
    (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (Lambda Gamma : ℕ)
    (tau : PositiveLayerWidth)
    (firstIndex : Definition57ExactPaperOAtomIndexing first)
    (secondIndex : Definition57ExactPaperOAtomIndexing second)
    (input : Configuration d first.molecule.data.incidence.lineCount → ℝ) :
    ∀ᵐ root : MoleculeRootConfiguration d second.molecule.data ∂volume,
      associatedIntegralEpsilonFactor d first.molecule.data epsilon *
          (∫ nonroot : MoleculeNonrootConfiguration d first.molecule.data,
            phaseFiberSumReal
              (fun initial => geometricTrajectory firstDeleted Identity.equivFin hd positive tau initial tau.1)
              (fun initial => canonicalNativePaperWeight first firstDeleted firstBounds
                hd positive Lambda Gamma tau firstIndex initial * input initial)
              (assembleMoleculeConfiguration Identity.equivFin
                (iso.rootConfigurationMeasurableEquiv d root, nonroot))) =
        associatedIntegralEpsilonFactor d second.molecule.data epsilon *
          ∫ nonroot : MoleculeNonrootConfiguration d second.molecule.data,
            phaseFiberSumReal
              (fun initial => geometricTrajectory secondDeleted Identity.equivFin hd positive tau initial tau.1)
              (fun initial => canonicalNativePaperWeight second secondDeleted secondBounds
                hd positive Lambda Gamma tau secondIndex initial * input (iso.configurationEquiv d initial))
              (assembleMoleculeConfiguration Identity.equivFin (root, nonroot)) :=
  ae_paperRoot_dataIso first second firstDeleted secondDeleted firstBounds secondBounds iso
    hd positive Lambda Gamma tau firstIndex secondIndex input

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
