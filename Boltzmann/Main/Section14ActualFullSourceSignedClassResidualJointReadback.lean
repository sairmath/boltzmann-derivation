module

public import Boltzmann.Main.Section14ActualFullSourceSignedResidualJointReadback
public import Boltzmann.HardSphere.Section5ActualSingleOrbitIntegrable
public import Boltzmann.HardSphere.Section14ActualSingleOOrbit

/-!
# The signed residual of the original full-F class orbit

Every native slot obtains physical-phase L1 from the actual whole/none
recovery and retained contraction before root Fubini. Its own signed mask
is retained. The genuine class average and Remark 5.13 paper average can
therefore be integrated termwise on the same physical root set.

The published slot readback gives the original whole-joint residual in
every permutation. Finite addition retains the original q! once, and its
absolute mass is bounded by the existing residual orbit joint mass. This
is the signed class consumer for the leading residual majorant; no leading
qualification or rate budget is assumed or concluded here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Main.Section14ActualFullSourceSignedClassResidualJointReadback

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.HardSphere Boltzmann.Statistical
open Section5ActualAE.Topological Section14ActualSingleOOrbit
open Boltzmann.Estimates.Section14ActualFNativePaperStep
open Section14ActualFullSourceSignedResidualJointReadback
open Section14ActualFullSourceLeadingResidualJointMajorant
open Section14ActualPaperRowIntegrability
open Boltzmann.Molecule.ComponentRestrictionConstruction
open scoped BigOperators ENNReal

noncomputable section

private def tensorFamily {d : ℕ} (fA : PhasePoint d → ℝ) :
    Definition514NormalizedRelabelingCoherentCumulant d where
  coherent := {
    value := fun H z => ∏ label : {label : ℕ // label ∈ H}, fA (z label)
    natural := fun equiv z => (Equiv.prod_comp equiv (fun label => fA (z label))).symm }
  empty_eq_one := by intro z; simp

private theorem noSingles
    {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    (M : Definition57ExactFAtRoot parameters ell Q) (H : Finset ℕ)
    (covers : ∀ line : M.1.data.incidence.Line, M.1.labels line ∈ H) :
    IsEmpty (Definition514SingleRoot M H) := by
  refine ⟨fun root => ?_⟩
  have unmarked := ((definition514CanonicalResidual_discarded_iff_single M H
    (definition57ExactComponentOfLine M.1 root.1)).mp root.2.2).1
  exact unmarked root.1 rfl (covers root.1)

private theorem residual_all
    {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    (M : Definition57ExactFAtRoot parameters ell Q) (H : Finset ℕ)
    (covers : ∀ line : M.1.data.incidence.Line, M.1.labels line ∈ H) :
    definition514CanonicalResidualComponents M.1 H = Finset.univ := by
  apply Finset.eq_univ_iff_forall.mpr
  intro component
  by_contra absent
  obtain ⟨root, _, owner⟩ := M.2.1.2.2.2.1 component
  exact ((definition514CanonicalResidual_discarded_iff_single M H component).mp absent).1
    root owner (covers root)

private def wholeNoneIso
    {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    (M : Definition57ExactFAtRoot parameters ell Q) (H : Finset ℕ)
    (covers : ∀ line : M.1.data.incidence.Line, M.1.labels line ∈ H) :
    PhysicalLabeledMoleculeIso M.1 (definition514ComponentPart M H none) := by
  change PhysicalLabeledMoleculeIso M.1
    (canonicalComponentRestrictionLabeledMolecule M.1 (definition514CanonicalResidualComponents M.1 H))
  rw [residual_all M H covers]
  exact M.1.canonicalComponentRestrictionAllPhysicalIso

section WholeToNone

variable {parameters : Definition57Parameters} {N ell s : ℕ} {fits : s ≤ N}
  (split : Definition510Equation525526PhysicalSplitBoundary N ell s parameters fits)
  (small : (definition510RootedTruncatedPenroseData (retainedBaseOriginal split) fits).AllRootComponentsSmall
    parameters.Lambda split.source.2.1.1)
  (H : Finset ℕ) (roots : Definition510Equation525PhysicalSourceHasPaperRoots split.source)
  (previous : H ⊆ ((canonicalSourceSplit split).retainedOwnerMolecule small).1.labels.labelSet)

private abbrev owner := (canonicalSourceSplit split).retainedOwnerMolecule small
private abbrev wholeMarked := markedActualInputMolecule split small H previous
private abbrev noneMarked := definition514CanonicalRetainedMarkedExactFAtRoot (wholeMarked split small H previous)

private theorem integrable_none_tensor_input
    (covers : ∀ line : (owner split small).1.data.incidence.Line, (owner split small).1.labels line ∈ H)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
    (fA : PhasePoint d → ℝ) (factorL1 : Integrable fA) :
    Integrable (markedActualNativeLocalOperator split small H roots hd positive tau none
      (definition514MarkedEquation542Input d (noneMarked split small H previous) fA
        ((tensorFamily fA).coherent.value H))) := by
  letI : IsEmpty (Definition514SingleRoot (owner split small) H) := noSingles (owner split small) H covers
  let physical := wholeNoneIso (owner split small) H covers
  let density := definition514MarkedEquation542Input d (wholeMarked split small H previous) fA
    ((tensorFamily fA).coherent.value H)
  have previousL1 : Integrable ((tensorFamily fA).coherent.value H) :=
    Integrable.fintype_prod_dep (fun _ => factorL1)
  have inputL1 : Integrable density :=
    definition514MarkedEquation542Input_integrable (wholeMarked split small H previous) factorL1 previousL1
  have joint := integrable_markedActualNativeRetainedOperator split small roots hd positive tau f0 finite density inputL1
  have preserving := moleculeDataIso_configurationEquiv_measurePreserving physical.dataIso d
  have pulled := preserving.integrable_comp_of_integrable joint
  apply pulled.congr
  have product := preserving.quasiMeasurePreserving.ae
    (ae_markedActualNativeRetainedInput_eq_componentProduct split small roots hd positive tau H previous)
  filter_upwards [product] with initial equal
  have law := equal fA (tensorFamily fA)
  simp only [Fintype.prod_option, Fintype.prod_empty, mul_one] at law
  have read := definition514WholeNoneConfiguration_read (owner split small) H physical initial
  erw [read] at law
  exact law

end WholeToNone

private theorem single_labels_preserving (d : ℕ) :
    MeasurePreserving (fun phase : PhasePoint d =>
      (fun _ : {label : ℕ // label ∈ Finset.Icc 1 1} => phase)) := by
  letI : Unique {label : ℕ // label ∈ Finset.Icc 1 1} :=
    { default := ⟨1, by simp⟩
      uniq := fun label => Subtype.ext
        (Nat.le_antisymm (Finset.mem_Icc.mp label.2).2 (Finset.mem_Icc.mp label.2).1) }
  letI : Fintype {label : ℕ // label ∈ Finset.Icc 1 1} :=
    Finset.Subtype.fintype (Finset.Icc 1 1)
  have preserving := (volume_preserving_funUnique {label : ℕ // label ∈ Finset.Icc 1 1}
    (PhasePoint d)).symm (MeasurableEquiv.funUnique _ _)
  have same : (Unique.fintype : Fintype {label : ℕ // label ∈ Finset.Icc 1 1}) =
      Finset.Subtype.fintype (Finset.Icc 1 1) := Subsingleton.elim _ _
  rw [same] at preserving
  exact preserving

private theorem presentation_covers
    {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    {marked : Definition514MarkedExactFAtRoot parameters ell Q} {two : 2 ≤ parameters.Lambda}
    (presentation : ActualMarkedScalarPresentation marked two)
    (complete : marked.previousLabels = marked.molecule.1.labels.labelSet)
    (line : ((canonicalSourceSplit (actualRealizedPairSplit two presentation.pair)).retainedOwnerMolecule
      presentation.small).1.data.incidence.Line) :
    ((canonicalSourceSplit (actualRealizedPairSplit two presentation.pair)).retainedOwnerMolecule
      presentation.small).1.labels line ∈ presentation.markedNone.previousLabels := by
  have labels : presentation.markedNone.previousLabels =
      Finset.Icc 1 marked.molecule.1.data.incidence.particleLineNumber := by
    change marked.previousLabels.image (section5ActualOrderedRootNormalizationPermutation marked.molecule.1) = _
    rw [complete, ← LabeledMolecule.postcomposeLabels_labelSet]
    exact section5ActualOrderedRootNormalizedMolecule_labelSet marked.molecule.1
  rw [labels]
  exact markedActualRootedBounds (actualRealizedPairSplit two presentation.pair) presentation.small
    (actualRealizedPairSplit_hasPaperRoots two presentation.pair) line

private theorem presented_scalar_integrable
    {parameters : Definition57Parameters} {ell : ℕ}
    {marked : Definition514MarkedExactFAtRoot parameters ell (Finset.Icc 1 1)}
    {two : 2 ≤ parameters.Lambda}
    (presentation : ActualMarkedScalarPresentation marked two)
    (complete : marked.previousLabels = marked.molecule.1.labels.labelSet)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
    (fA : PhasePoint d → ℝ) (factorL1 : Integrable fA) :
    Integrable (fun phase : PhasePoint d =>
      associatedIntegralEpsilonFactor d presentation.markedNone.molecule.1.data epsilon *
        ∫ nonroot : MoleculeNonrootConfiguration d presentation.markedNone.molecule.1.data,
          markedActualNativeLocalOperator (actualRealizedPairSplit two presentation.pair)
            presentation.small presentation.markedNone.previousLabels
            (actualRealizedPairSplit_hasPaperRoots two presentation.pair) hd positive tau none
            (definition514MarkedEquation542Input d presentation.markedNone fA
              (presentation.pullbackCumulant d ((tensorFamily fA).coherent.value marked.previousLabels)))
            (assembleMoleculeConfiguration
              (MoleculeDataIso.canonicalNormalizedLineLabeling presentation.markedNone.molecule.1.data)
              ((presentation.noneIso.dataIso.rootConfigurationMeasurableEquiv d).symm
                (definition514RootConfigurationOfLabels d marked (fun _ => phase)), nonroot))) := by
  let split := actualRealizedPairSplit two presentation.pair
  let roots := actualRealizedPairSplit_hasPaperRoots two presentation.pair
  have inputs : presentation.pullbackCumulant d ((tensorFamily fA).coherent.value marked.previousLabels) =
      (tensorFamily fA).coherent.value presentation.markedNone.previousLabels := by
    funext z
    exact ((tensorFamily fA).coherent.natural presentation.previousLabelEquiv z).symm
  rw [inputs]
  have joint := integrable_none_tensor_input split presentation.small presentation.markedNone.previousLabels
    roots presentation.previousSubset (presentation_covers presentation complete) hd positive tau f0 finite fA factorL1
  have marginal := actualNativeRootMarginal_integrable presentation.markedNone.molecule.1.data _ joint
  let rootMap := presentation.noneIso.dataIso.rootConfigurationMeasurableEquiv d
  have preserving := (((presentation.noneIso.dataIso.measurePreserving_rootConfigurationMeasurableEquiv d).symm rootMap).comp
    (definition514RootConfigurationOfLabels_measurePreserving marked d)).comp (single_labels_preserving d)
  exact (preserving.integrable_comp_of_integrable marginal).const_mul _

private theorem allMarked_tensor_input
    {parameters : Definition57Parameters} {ell d : ℕ} {Q : Finset ℕ}
    (marked : Definition514MarkedExactFAtRoot parameters ell Q)
    (complete : marked.previousLabels = marked.molecule.1.labels.labelSet)
    (fA : PhasePoint d → ℝ)
    (initial : Configuration d marked.molecule.1.data.incidence.lineCount) :
    definition514MarkedEquation542Input d marked fA
        ((tensorFamily fA).coherent.value marked.previousLabels) initial =
      ∏ line : marked.molecule.1.data.incidence.Line, fA (initial line.val) := by
  have member (line : marked.molecule.1.data.incidence.Line) :
      marked.molecule.1.labels line ∈ marked.previousLabels := by
    rw [complete]
    exact (marked.molecule.1.labels.mem_labelSet _).mpr ⟨line, rfl⟩
  let names : marked.molecule.1.data.incidence.Line ≃ {label : ℕ // label ∈ marked.previousLabels} :=
    Equiv.ofBijective (fun line => ⟨marked.molecule.1.labels line, member line⟩)
      ⟨by
        intro first second same
        exact marked.molecule.1.labels.injective (congrArg Subtype.val same), by
        intro label
        obtain ⟨line, same⟩ := (marked.molecule.1.labels.mem_labelSet _).mp
          (marked.previousLabels_subset label.2)
        exact ⟨line, Subtype.ext same⟩⟩
  have product : (∏ line : marked.molecule.1.data.incidence.Line, fA (initial line.val)) =
      ∏ label : {label : ℕ // label ∈ marked.previousLabels},
        fA (initial (definition514MarkedLineOfPreviousLabel marked label).val) := by
    apply Fintype.prod_equiv names
    intro line
    have reader : definition514MarkedLineOfPreviousLabel marked (names line) = line := by
      apply marked.molecule.1.labels.injective
      exact definition514MarkedLineOfPreviousLabel_label marked (names line)
    rw [reader]
  simp only [definition514MarkedEquation542Input, member, ite_eq_left, Finset.prod_const_one,
    one_mul, tensorFamily, definition514MarkedLabelConfigurationOfFull]
  exact product.symm

private theorem presented_tensor_input
    {parameters : Definition57Parameters} {ell : ℕ}
    {Q : Finset ℕ} {marked : Definition514MarkedExactFAtRoot parameters ell Q}
    {two : 2 ≤ parameters.Lambda} (presentation : ActualMarkedScalarPresentation marked two)
    (complete : marked.previousLabels = marked.molecule.1.labels.labelSet)
    {d : ℕ} (fA : PhasePoint d → ℝ)
    (initial : Configuration d presentation.markedNone.molecule.1.data.incidence.lineCount) :
    definition514MarkedEquation542Input d presentation.markedNone fA
        (presentation.pullbackCumulant d ((tensorFamily fA).coherent.value marked.previousLabels)) initial =
      ∏ line : presentation.markedNone.molecule.1.data.incidence.Line, fA (initial line.val) := by
  rw [presentation.input_readback, allMarked_tensor_input marked complete]
  apply Fintype.prod_equiv presentation.noneIso.dataIso.incidenceIso.lineEquiv
  intro line
  apply congrArg fA
  change initial (presentation.noneIso.dataIso.incidenceIso.lineEquiv
    (Identity.equivFin.symm line.val)).val =
      initial (presentation.noneIso.dataIso.incidenceIso.lineEquiv line).val
  exact congrArg (fun oldLine => initial (presentation.noneIso.dataIso.incidenceIso.lineEquiv oldLine).val)
    (Identity.equivFin.symm_apply_apply line)

private theorem presented_constant_root
    {parameters : Definition57Parameters} {ell : ℕ}
    {Q : Finset ℕ} {marked : Definition514MarkedExactFAtRoot parameters ell Q}
    {two : 2 ≤ parameters.Lambda} (presentation : ActualMarkedScalarPresentation marked two)
    {d : ℕ} (phase : PhasePoint d) :
    (presentation.noneIso.dataIso.rootConfigurationMeasurableEquiv d).symm
        (definition514RootConfigurationOfLabels d marked (fun _ => phase)) = fun _ => phase := by
  apply (presentation.noneIso.dataIso.rootConfigurationMeasurableEquiv d).injective
  rw [MeasurableEquiv.apply_symm_apply]
  funext root
  exact (presentation.noneIso.dataIso.rootConfigurationMeasurableEquiv_apply d (fun _ => phase) root).symm

private def singleAllMarked
    {parameters : Definition57Parameters} {ell : ℕ} (M : Definition57ExactF parameters ell 1) :
    Definition514MarkedExactFAtRoot parameters ell (Finset.Icc 1 1) where
  molecule := ⟨M.1, (definition57ExactIsFRepresentativeAtRoot_Icc_iff parameters ell 1 M.1).mpr M.2⟩
  previousLabels := M.1.labels.labelSet
  previousLabels_subset := Finset.Subset.refl _

private theorem orbit_complete
    {parameters : Definition57Parameters} {ell : ℕ} (M : Definition57ExactF parameters ell 1)
    (permutation : NonrootLinePermutation (definition514QNormalizedMarkedExactFAtRoot (singleAllMarked M)).molecule.1) :
    let marked := definition514MarkedRelabelByNonrootPermutation
      (definition514QNormalizedMarkedExactFAtRoot (singleAllMarked M)) permutation
    marked.previousLabels = marked.molecule.1.labels.labelSet := by
  let normalized := definition514QNormalizedMarkedExactFAtRoot (singleAllMarked M)
  let marked := definition514MarkedRelabelByNonrootPermutation normalized permutation
  apply Finset.Subset.antisymm marked.previousLabels_subset
  intro label member
  obtain ⟨line, rfl⟩ := (marked.molecule.1.labels.mem_labelSet _).mp member
  apply (definition514MarkedRelabelByNonrootPermutation_previous_mem_iff normalized permutation line).mpr
  apply (definition514_mem_previousLabelsUnderLabeling_iff
    (singleAllMarked M).molecule.1.labels normalized.molecule.1.labels (singleAllMarked M).previousLabels line).mpr
  exact (M.1.labels.mem_labelSet _).mpr ⟨line, rfl⟩

private def presentedTensorRow
    {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    {marked : Definition514MarkedExactFAtRoot parameters ell Q}
    {two : 2 ≤ parameters.Lambda} (presentation : ActualMarkedScalarPresentation marked two)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (tau : PositiveLayerWidth) (g : PhasePoint d → ℝ) (phase : PhasePoint d) : ℝ :=
  let split := actualRealizedPairSplit two presentation.pair
  let roots := actualRealizedPairSplit_hasPaperRoots two presentation.pair
  associatedIntegralEpsilonFactor d presentation.markedNone.molecule.1.data epsilon *
    ∫ nonroot : MoleculeNonrootConfiguration d presentation.markedNone.molecule.1.data,
      markedActualNativeLocalOperator split presentation.small presentation.markedNone.previousLabels
        roots hd positive tau none
        (fun initial => ∏ line : presentation.markedNone.molecule.1.data.incidence.Line, g (initial line.val))
        (assembleMoleculeConfiguration
          (MoleculeDataIso.canonicalNormalizedLineLabeling presentation.markedNone.molecule.1.data)
          ((fun _ => phase), nonroot))

private theorem presentedTensorRow_integrable
    {parameters : Definition57Parameters} {ell : ℕ}
    {marked : Definition514MarkedExactFAtRoot parameters ell (Finset.Icc 1 1)}
    {two : 2 ≤ parameters.Lambda}
    (presentation : ActualMarkedScalarPresentation marked two)
    (complete : marked.previousLabels = marked.molecule.1.labels.labelSet)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
    (g : PhasePoint d → ℝ) (gIntegrable : Integrable g volume) :
    Integrable (presentedTensorRow presentation hd positive tau g) volume := by
  have result := presented_scalar_integrable presentation complete hd positive tau f0 finite g gIntegrable
  have input : definition514MarkedEquation542Input d presentation.markedNone g
      (presentation.pullbackCumulant d ((tensorFamily g).coherent.value marked.previousLabels)) =
      fun initial => ∏ line : presentation.markedNone.molecule.1.data.incidence.Line, g (initial line.val) := by
    funext initial
    exact presented_tensor_input presentation complete g initial
  simp_rw [input, presented_constant_root] at result
  exact result

private theorem tensorRow_presented
    {parameters : Definition57Parameters} {ell d : ℕ}
    (M : Definition57ExactF parameters ell 1) (two : 2 ≤ parameters.Lambda)
    (supported : M.1.data.IsFull ∧ M.1.data.incidence.linkCount = 0)
    (permutation : NonrootLinePermutation
      (definition57ExactFRemark513NormalizedRepresentative parameters ell 1 M).1)
    (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (g : PhasePoint d → ℝ) (phase : PhasePoint d) :
    actualSingleOrbitTensorRow M two supported permutation hd positive tau g phase =
      presentedTensorRow (actualSingleOOrbitPresentation M two supported permutation) hd positive tau g phase := by
  unfold actualSingleOrbitTensorRow
  conv_lhs =>
    arg 1
    change actualSingleOOrbitPresentation M two supported permutation
  generalize actualSingleOOrbitPresentation M two supported permutation = presentation
  rfl

private theorem tensorRow_integrable
    {parameters : Definition57Parameters} {ell d : ℕ}
    (M : Definition57ExactF parameters ell 1) (two : 2 ≤ parameters.Lambda)
    (supported : M.1.data.IsFull ∧ M.1.data.incidence.linkCount = 0)
    (permutation : NonrootLinePermutation
      (definition57ExactFRemark513NormalizedRepresentative parameters ell 1 M).1)
    (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
    (g : PhasePoint d → ℝ) (gIntegrable : Integrable g volume) :
    Integrable (actualSingleOrbitTensorRow M two supported permutation hd positive tau g) volume := by
  have presented := presentedTensorRow_integrable
    (actualSingleOOrbitPresentation M two supported permutation) (orbit_complete M permutation)
    hd positive tau f0 finite g gIntegrable
  exact presented.congr (ae_of_all _ fun phase =>
    (tensorRow_presented M two supported permutation hd positive tau g phase).symm)

private theorem setIntegral_finite_average {X I : Type*} [MeasurableSpace X] [Fintype I]
    (mu : Measure X) (family : I → X → ℝ) (allL1 : ∀ index, Integrable (family index) mu)
    (denominator : ℝ) (s : Set X) :
    (∫ point in s, (∑ index, family index point) / denominator ∂mu) =
      (∑ index, ∫ point in s, family index point ∂mu) / denominator := by
  rw [integral_div]
  exact congrArg (fun value : ℝ => value / denominator)
    (integral_finsetSum Finset.univ (fun index _ => (allL1 index).restrict))

private theorem finite_residual_average {I : Type*} [Fintype I]
    (native paper joint : I → ℝ) (mass : I → ℝ≥0∞)
    (scale denominator : ℝ) (denominatorPositive : 0 < denominator)
    (slotRead : ∀ index, native index - paper index = scale * joint index)
    (slotBound : ∀ index, ENNReal.ofReal |native index - paper index| ≤ mass index) :
    ((∑ index, native index) / denominator - (∑ index, paper index) / denominator) =
        (scale / denominator) * ∑ index, joint index ∧
      ENNReal.ofReal |(∑ index, native index) / denominator - (∑ index, paper index) / denominator| ≤
        (∑ index, mass index) / ENNReal.ofReal denominator := by
  have difference : (∑ index, native index) / denominator - (∑ index, paper index) / denominator =
      (∑ index, (native index - paper index)) / denominator := by
    rw [Finset.sum_sub_distrib]
    ring
  constructor
  · rw [difference]
    simp_rw [slotRead]
    rw [← Finset.mul_sum]
    ring
  · rw [difference, abs_div, abs_of_pos denominatorPositive,
      ENNReal.ofReal_div_of_pos denominatorPositive]
    apply ENNReal.div_le_div_right
    exact (show ENNReal.ofReal |∑ index, (native index - paper index)| ≤
        ∑ index, ENNReal.ofReal |native index - paper index| from by
      simpa only [Real.enorm_eq_ofReal_abs] using
        (enorm_sum_le Finset.univ (fun index => native index - paper index))).trans
      (Finset.sum_le_sum (fun index _ => slotBound index))

/-- The original full-F class keeps all native and paper permutation slots
and its printed factorial. Their signed difference reads the complete
original residual joint sum and is bounded by its existing orbit mass. -/
theorem actualFNativePaperClass_residualJoint_readback
    {parameters : Definition57Parameters} {ell d : ℕ}
    (cls : Definition511T parameters ell) (two : 2 ≤ parameters.Lambda)
    (supported : (Quotient.out cls).1.data.IsFull ∧ (Quotient.out cls).1.data.incidence.linkCount = 0)
    (hasAtom : Nonempty (Quotient.out cls).1.data.incidence.Atom)
    (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
    (schedule : (Quotient.out cls).1.data.incidence.Definition73AtomLinearization)
    (presentations : (Quotient.out cls).1.data.incidence.Definition73AtomBranchPresentationFamily)
    (g : PhasePoint d → ℝ) (gMeasurable : Measurable g) (gIntegrable : Integrable g volume)
    (s : Set (PhasePoint d)) (hs : MeasurableSet s) :
    let M := Quotient.out cls
    let P := definition57ExactFRemark513NormalizedRepresentative parameters ell 1 M
    let denominator : ℝ := ((definition537Definition511FParticleCount cls - 1).factorial : ℝ)
    let difference := (∫ phase in s, actualSingleClassOrbitScalar cls two hd positive tau g phase ∂volume) -
      ∫ phase in s, (∑ permutation : NonrootLinePermutation P.1,
        actualFNativePaperRow (actualFNativePaperGeometry parameters ell)
          (definition57ExactFRelabelByNonrootPermutation parameters ell 1 P permutation)
          epsilon tau g phase) / denominator ∂volume
    difference = (associatedIntegralEpsilonFactor d M.1.data epsilon / denominator) *
        ∑ permutation : NonrootLinePermutation P.1,
          ∫ state, actualFullSourceLeadingResidualRootJointTest M two supported permutation
            hd positive tau g s state
            ∂schedule.definition73ScheduledRegularJointMeasure (d := d) presentations epsilon ∧
      ENNReal.ofReal |difference| ≤
        actualFullSourceLeadingResidualOrbitJointMass M two supported hd positive tau schedule presentations g s := by
  dsimp only
  let M := Quotient.out cls
  let P := definition57ExactFRemark513NormalizedRepresentative parameters ell 1 M
  let denominator : ℝ := ((definition537Definition511FParticleCount cls - 1).factorial : ℝ)
  have sameClass : definition511FClass parameters ell 1 M = cls := Quotient.out_eq cls
  have count : definition537Definition511FParticleCount cls = M.1.data.incidence.particleLineNumber := by
    rw [← sameClass, definition537Definition511FParticleCount_mk]
  have denominatorPositive : 0 < denominator := by
    change (0 : ℝ) < ((definition537Definition511FParticleCount cls - 1).factorial : ℝ)
    exact_mod_cast Nat.factorial_pos (definition537Definition511FParticleCount cls - 1)
  let native : NonrootLinePermutation P.1 → PhasePoint d → ℝ :=
    fun permutation => actualSingleOrbitTensorRow M two supported permutation hd positive tau g
  let paper : NonrootLinePermutation P.1 → PhasePoint d → ℝ :=
    fun permutation => actualFNativePaperRow (actualFNativePaperGeometry parameters ell)
      (definition57ExactFRelabelByNonrootPermutation parameters ell 1 P permutation) epsilon tau g
  have nativeL1 : ∀ permutation, Integrable (native permutation) volume :=
    fun permutation => tensorRow_integrable M two supported permutation hd positive tau f0 finite g gIntegrable
  have paperL1 : ∀ permutation, Integrable (paper permutation) volume :=
    fun permutation => actualFNativePaperRow_integrable (actualFNativePaperGeometry parameters ell)
      (definition57ExactFRelabelByNonrootPermutation parameters ell 1 P permutation)
      (lt_of_lt_of_le (by decide : 0 < 2) hd) positive tau g gMeasurable gIntegrable
  have nativeIntegral : (∫ phase in s, actualSingleClassOrbitScalar cls two hd positive tau g phase ∂volume) =
      (∑ permutation, ∫ phase in s, native permutation phase ∂volume) / denominator := by
    calc
      _ = ∫ phase in s, (∑ permutation, native permutation phase) / denominator ∂volume :=
        integral_congr_ae (ae_restrict_of_ae
          (ae_actualSingleClassOrbitScalar_eq_average cls M sameClass two supported hd positive tau g))
      _ = _ := setIntegral_finite_average volume native nativeL1 denominator s
  have paperIntegral : (∫ phase in s, (∑ permutation, paper permutation phase) / denominator ∂volume) =
      (∑ permutation, ∫ phase in s, paper permutation phase ∂volume) / denominator :=
    setIntegral_finite_average volume paper paperL1 denominator s
  let joint : NonrootLinePermutation P.1 → ℝ := fun permutation =>
    ∫ state, actualFullSourceLeadingResidualRootJointTest M two supported permutation hd positive tau g s state
      ∂schedule.definition73ScheduledRegularJointMeasure (d := d) presentations epsilon
  let mass : NonrootLinePermutation P.1 → ℝ≥0∞ := fun permutation =>
    actualFullSourceLeadingResidualJointMass M two supported permutation hd positive tau schedule presentations g s
  have slots := fun permutation : NonrootLinePermutation P.1 =>
    actualFNativePaperSlot_residualJoint_readback M two supported hasAtom permutation hd positive tau
      schedule presentations g gMeasurable gIntegrable s hs
  have assembled := finite_residual_average
    (fun permutation => ∫ phase in s, native permutation phase ∂volume)
    (fun permutation => ∫ phase in s, paper permutation phase ∂volume)
    joint mass (associatedIntegralEpsilonFactor d M.1.data epsilon) denominator denominatorPositive
    (fun permutation => (slots permutation).2.1) (fun permutation => (slots permutation).2.2)
  have massRead : (∑ permutation, mass permutation) / ENNReal.ofReal denominator =
      actualFullSourceLeadingResidualOrbitJointMass M two supported hd positive tau schedule presentations g s := by
    change (∑ permutation : NonrootLinePermutation P.1,
        actualFullSourceLeadingResidualJointMass M two supported permutation hd positive tau schedule presentations g s) /
        ENNReal.ofReal ((definition537Definition511FParticleCount cls - 1).factorial : ℝ) = _
    rw [count, ENNReal.ofReal_natCast]
    rfl
  rw [nativeIntegral, paperIntegral]
  exact ⟨assembled.1, assembled.2.trans_eq massRead⟩

end

end Boltzmann.Main.Section14ActualFullSourceSignedClassResidualJointReadback
