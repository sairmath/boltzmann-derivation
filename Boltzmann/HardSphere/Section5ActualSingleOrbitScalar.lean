module

public import Boltzmann.HardSphere.Section5ActualSingleClassScalar
public import Boltzmann.HardSphere.Section5ActualMarkedOrbitScalar

/-!
# The complete actual single orbit on the original T class

The original one-root representative and quotient are retained. All marking
below is auxiliary: a constructed coherent tensor family turns its marked
input back into the tensor on every line. The existing actual marked orbit
then supplies every nonroot permutation, its original factorial denominator,
and its unsupported zero branch. Its existing termwise AE reindexing supplies
representative independence on the genuine one-phase volume.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5ActualAE.Topological

open Classical MeasureTheory Boltzmann.Molecule
open scoped BigOperators

noncomputable section

private def tensorFamily {d : ℕ} (fA : PhasePoint d → ℝ) :
    Definition514RelabelingCoherentCumulant d where
  value H z := ∏ label : {label : ℕ // label ∈ H}, fA (z label)
  natural equiv z := (Equiv.prod_comp equiv (fun label => fA (z label))).symm

private def singleAllMarked
    {parameters : Definition57Parameters} {ell : ℕ}
    (M : Definition57ExactF parameters ell 1) :
    Definition514MarkedExactFAtRoot parameters ell (Finset.Icc 1 1) where
  molecule := ⟨M.1, (definition57ExactIsFRepresentativeAtRoot_Icc_iff parameters ell 1 M.1).mpr M.2⟩
  previousLabels := M.1.labels.labelSet
  previousLabels_subset := Finset.Subset.refl _

private theorem singleAllMarked_qualified
    {parameters : Definition57Parameters} {ell : ℕ}
    (M : Definition57ExactF parameters ell 1) :
    Definition514RootDescendsIntoLabels (singleAllMarked M).molecule.1
      (singleAllMarked M).previousLabels := by
  refine ⟨Finset.Subset.refl _, ?_⟩
  intro root _
  apply Or.inr
  refine ⟨root, ?_, Or.inl rfl⟩
  apply (M.1.labels.mem_linesLabeledBy M.1.labels.labelSet root).mpr
  exact (M.1.labels.mem_labelSet _).mpr ⟨root, rfl⟩

private def singleAllMarkedIso
    {parameters : Definition57Parameters} {ell : ℕ}
    {first second : Definition57ExactF parameters ell 1}
    (iso : LabeledMoleculeIso first.1 second.1) :
    Definition514MarkedExactFAtRootIso (singleAllMarked first) (singleAllMarked second) where
  moleculeIso := iso
  previous_mem_map line := by
    constructor
    · intro _
      exact (first.1.labels.mem_labelSet _).mpr ⟨line, rfl⟩
    · intro _
      exact (second.1.labels.mem_labelSet _).mpr ⟨iso.dataIso.incidenceIso.lineEquiv line, rfl⟩

private theorem single_root_labels_preserving (d : ℕ) :
    MeasurePreserving (fun phase : PhasePoint d =>
      (fun _ : {label : ℕ // label ∈ Finset.Icc 1 1} => phase)) := by
  letI : Unique {label : ℕ // label ∈ Finset.Icc 1 1} :=
    { default := ⟨1, by simp⟩
      uniq := fun label => Subtype.ext
        (Nat.le_antisymm (Finset.mem_Icc.mp label.2).2 (Finset.mem_Icc.mp label.2).1) }
  exact (volume_preserving_funUnique {label : ℕ // label ∈ Finset.Icc 1 1}
    (PhasePoint d)).symm
      (MeasurableEquiv.funUnique {label : ℕ // label ∈ Finset.Icc 1 1} (PhasePoint d))

private theorem allMarked_tensor_input
    {parameters : Definition57Parameters} {ell d : ℕ} {Q : Finset ℕ}
    (marked : Definition514MarkedExactFAtRoot parameters ell Q)
    (complete : marked.previousLabels = marked.molecule.1.labels.labelSet)
    (fA : PhasePoint d → ℝ)
    (initial : Configuration d marked.molecule.1.data.incidence.lineCount) :
    definition514MarkedEquation542Input d marked fA
        ((tensorFamily fA).value marked.previousLabels) initial =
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

variable {parameters : Definition57Parameters} {ell : ℕ}

private abbrev singleNormal (M : Definition57ExactF parameters ell 1) :=
  definition514QNormalizedMarkedExactFAtRoot (singleAllMarked M)

private abbrev singleOrbitMarked (M : Definition57ExactF parameters ell 1)
    (permutation : NonrootLinePermutation (singleNormal M).molecule.1) :=
  definition514MarkedRelabelByNonrootPermutation (singleNormal M) permutation

private theorem singleOrbitMarked_complete
    (M : Definition57ExactF parameters ell 1)
    (permutation : NonrootLinePermutation (singleNormal M).molecule.1) :
    (singleOrbitMarked M permutation).previousLabels =
      (singleOrbitMarked M permutation).molecule.1.labels.labelSet := by
  apply Finset.Subset.antisymm (singleOrbitMarked M permutation).previousLabels_subset
  intro label member
  obtain ⟨line, rfl⟩ := ((singleOrbitMarked M permutation).molecule.1.labels.mem_labelSet _).mp member
  apply (definition514MarkedRelabelByNonrootPermutation_previous_mem_iff
    (singleNormal M) permutation line).mpr
  apply (definition514_mem_previousLabelsUnderLabeling_iff
    (singleAllMarked M).molecule.1.labels (singleNormal M).molecule.1.labels
    (singleAllMarked M).previousLabels line).mpr
  exact (M.1.labels.mem_labelSet _).mpr ⟨line, rfl⟩

private def singleOrbitPresentation
    (M : Definition57ExactF parameters ell 1) (two : 2 ≤ parameters.Lambda)
    (supported : M.1.data.IsFull ∧ M.1.data.incidence.linkCount = 0)
    (permutation : NonrootLinePermutation (singleNormal M).molecule.1) :
    ActualMarkedScalarPresentation (singleOrbitMarked M permutation) two :=
  actualMarkedRepresentativeOrbitPresentation (singleAllMarked M)
    (singleAllMarked_qualified M) two supported permutation

private def presentedTensorRow
    {Q : Finset ℕ} {marked : Definition514MarkedExactFAtRoot parameters ell Q}
    {two : 2 ≤ parameters.Lambda} (presentation : ActualMarkedScalarPresentation marked two)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (fA : PhasePoint d → ℝ) (phase : PhasePoint d) : ℝ :=
  let split := actualRealizedPairSplit two presentation.pair
  let roots := actualRealizedPairSplit_hasPaperRoots two presentation.pair
  associatedIntegralEpsilonFactor d presentation.markedNone.molecule.1.data epsilon *
    ∫ nonroot : MoleculeNonrootConfiguration d presentation.markedNone.molecule.1.data,
      markedActualNativeLocalOperator split presentation.small presentation.markedNone.previousLabels
        roots hd positive tau none
        (fun initial => ∏ line : presentation.markedNone.molecule.1.data.incidence.Line, fA (initial line.val))
        (assembleMoleculeConfiguration
          (MoleculeDataIso.canonicalNormalizedLineLabeling presentation.markedNone.molecule.1.data)
          ((fun _ => phase), nonroot))

private theorem presented_tensor_input
    {Q : Finset ℕ} {marked : Definition514MarkedExactFAtRoot parameters ell Q}
    {two : 2 ≤ parameters.Lambda} (presentation : ActualMarkedScalarPresentation marked two)
    (complete : marked.previousLabels = marked.molecule.1.labels.labelSet)
    {d : ℕ} (fA : PhasePoint d → ℝ)
    (initial : Configuration d presentation.markedNone.molecule.1.data.incidence.lineCount) :
    definition514MarkedEquation542Input d presentation.markedNone fA
        (presentation.pullbackCumulant d ((tensorFamily fA).value marked.previousLabels)) initial =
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
    {Q : Finset ℕ} {marked : Definition514MarkedExactFAtRoot parameters ell Q}
    {two : 2 ≤ parameters.Lambda} (presentation : ActualMarkedScalarPresentation marked two)
    {d : ℕ} (phase : PhasePoint d) :
    (presentation.noneIso.dataIso.rootConfigurationMeasurableEquiv d).symm
        (definition514RootConfigurationOfLabels d marked (fun _ => phase)) = fun _ => phase := by
  apply (presentation.noneIso.dataIso.rootConfigurationMeasurableEquiv d).injective
  rw [MeasurableEquiv.apply_symm_apply]
  funext root
  exact (presentation.noneIso.dataIso.rootConfigurationMeasurableEquiv_apply d (fun _ => phase) root).symm

/-- The literal actual tensor integral in one slot of the original T orbit.
The slot is an original nonroot permutation after the existing normalization;
its operator is the exact presentation already used by the marked average. -/
def actualSingleOrbitTensorRow
    (M : Definition57ExactF parameters ell 1) (two : 2 ≤ parameters.Lambda)
    (supported : M.1.data.IsFull ∧ M.1.data.incidence.linkCount = 0)
    (permutation : NonrootLinePermutation (singleNormal M).molecule.1)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (fA : PhasePoint d → ℝ) : PhasePoint d → ℝ :=
  presentedTensorRow (singleOrbitPresentation M two supported permutation) hd positive tau fA

/-- The original single representative's complete actual nonconstant orbit.
The all marking occurs only inside its tensor presentation. In particular,
the original nonroot permutation carrier and q! denominator are inherited
from the existing marked average, including its unsupported zero branch. -/
def actualSingleRepresentativeOrbitScalar
    (M : Definition57ExactF parameters ell 1)
    (two : 2 ≤ parameters.Lambda)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (fA : PhasePoint d → ℝ) (phase : PhasePoint d) : ℝ :=
  actualMarkedRepresentativeOrbitScalar (singleAllMarked M) (singleAllMarked_qualified M)
    two hd positive tau fA (tensorFamily fA) (fun _ => phase)

/-- The auxiliary full marking reads back the actual tensor in EVERY slot.
The entire original nonconstant orbit and its q! denominator remain visible. -/
theorem actualSingleRepresentativeOrbitScalar_eq_average
    (M : Definition57ExactF parameters ell 1) (two : 2 ≤ parameters.Lambda)
    (supported : M.1.data.IsFull ∧ M.1.data.incidence.linkCount = 0)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (fA : PhasePoint d → ℝ) (phase : PhasePoint d) :
    actualSingleRepresentativeOrbitScalar M two hd positive tau fA phase =
      (∑ permutation : NonrootLinePermutation (singleNormal M).molecule.1,
        actualSingleOrbitTensorRow M two supported permutation hd positive tau fA phase) /
        (M.1.data.layers.nonrootLineNumber.factorial : ℝ) := by
  unfold actualSingleRepresentativeOrbitScalar actualMarkedRepresentativeOrbitScalar
  have markedSupported : (singleAllMarked M).molecule.1.data.IsFull ∧
      (singleAllMarked M).molecule.1.data.incidence.linkCount = 0 := supported
  rw [dite_eq_left markedSupported]
  change _ / (M.1.data.layers.nonrootLineNumber.factorial : ℝ) = _
  apply congrArg (fun numerator : ℝ => numerator / (M.1.data.layers.nonrootLineNumber.factorial : ℝ))
  apply Finset.sum_congr rfl
  intro permutation _
  let presentation := singleOrbitPresentation M two supported permutation
  have input : definition514MarkedEquation542Input d presentation.markedNone fA
      (presentation.pullbackCumulant d ((tensorFamily fA).value
        (singleOrbitMarked M permutation).previousLabels)) =
      fun initial => ∏ line : presentation.markedNone.molecule.1.data.incidence.Line, fA (initial line.val) := by
    funext initial
    exact presented_tensor_input presentation (singleOrbitMarked_complete M permutation) fA initial
  change associatedIntegralEpsilonFactor d presentation.markedNone.molecule.1.data epsilon *
      (∫ nonroot : MoleculeNonrootConfiguration d presentation.markedNone.molecule.1.data,
        markedActualNativeLocalOperator (actualRealizedPairSplit two presentation.pair)
          presentation.small presentation.markedNone.previousLabels
          (actualRealizedPairSplit_hasPaperRoots two presentation.pair) hd positive tau none
          (definition514MarkedEquation542Input d presentation.markedNone fA
            (presentation.pullbackCumulant d ((tensorFamily fA).value
              (singleOrbitMarked M permutation).previousLabels)))
          (assembleMoleculeConfiguration
            (MoleculeDataIso.canonicalNormalizedLineLabeling presentation.markedNone.molecule.1.data)
            ((presentation.noneIso.dataIso.rootConfigurationMeasurableEquiv d).symm
              (definition514RootConfigurationOfLabels d (singleOrbitMarked M permutation) (fun _ => phase)), nonroot))) =
      presentedTensorRow presentation hd positive tau fA phase
  rw [input, presented_constant_root]
  rfl

/-- The existing marked termwise finite reindexing gives equality on phase
volume for the complete single orbit. No individual term is made constant. -/
theorem ae_actualSingleRepresentativeOrbitScalar_eq_of_iso
    {first second : Definition57ExactF parameters ell 1}
    (iso : LabeledMoleculeIso first.1 second.1)
    (two : 2 ≤ parameters.Lambda)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (fA : PhasePoint d → ℝ) :
    ∀ᵐ phase : PhasePoint d ∂volume,
      actualSingleRepresentativeOrbitScalar second two hd positive tau fA phase =
        actualSingleRepresentativeOrbitScalar first two hd positive tau fA phase := by
  exact (single_root_labels_preserving d).quasiMeasurePreserving.ae
    (ae_actualMarkedRepresentativeOrbitScalar_eq_of_iso (singleAllMarkedIso iso)
      (singleAllMarked_qualified first) (singleAllMarked_qualified second)
      two hd positive tau fA (tensorFamily fA))

/-- Scalar on the ORIGINAL Definition-5.11 T quotient. The class is never
replaced by the auxiliary all-marked quotient; its original empty-marked
image remains `definition514SingleClassMarkedEmbedding parameters ell cls`. -/
def actualSingleClassOrbitScalar
    (cls : Definition511T parameters ell)
    (two : 2 ≤ parameters.Lambda)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (fA : PhasePoint d → ℝ) : PhasePoint d → ℝ :=
  actualSingleRepresentativeOrbitScalar (Quotient.out cls) two hd positive tau fA

/-- Every original T representative reads the same class scalar almost
everywhere at its one phase point, with its whole factorial-normalized
orbit. The single class equality is the original labeled-molecule quotient. -/
theorem ae_actualSingleClassOrbitScalar_readback
    (cls : Definition511T parameters ell)
    (M : Definition57ExactF parameters ell 1)
    (sameClass : definition511FClass parameters ell 1 M = cls)
    (two : 2 ≤ parameters.Lambda)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (fA : PhasePoint d → ℝ) :
    ∀ᵐ phase : PhasePoint d ∂volume,
      actualSingleClassOrbitScalar cls two hd positive tau fA phase =
        actualSingleRepresentativeOrbitScalar M two hd positive tau fA phase := by
  have sameRepresentatives : definition511FClass parameters ell 1 M =
      definition511FClass parameters ell 1 (Quotient.out cls) :=
    sameClass.trans (Quotient.out_eq cls).symm
  obtain ⟨iso⟩ := (definition511FClass_eq_iff parameters ell 1 M (Quotient.out cls)).mp sameRepresentatives
  exact ae_actualSingleRepresentativeOrbitScalar_eq_of_iso iso two hd positive tau fA

/-- The original T class scalar is the whole actual tensor-row average,
with the printed q = particleCount - 1 factorial. This is the single factor
accepted by the nonconstant (5.61) finite product/class-sum reindexing. -/
theorem ae_actualSingleClassOrbitScalar_eq_average
    (cls : Definition511T parameters ell)
    (M : Definition57ExactF parameters ell 1)
    (sameClass : definition511FClass parameters ell 1 M = cls)
    (two : 2 ≤ parameters.Lambda)
    (supported : M.1.data.IsFull ∧ M.1.data.incidence.linkCount = 0)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (fA : PhasePoint d → ℝ) :
    ∀ᵐ phase : PhasePoint d ∂volume,
      actualSingleClassOrbitScalar cls two hd positive tau fA phase =
        (∑ permutation : NonrootLinePermutation (singleNormal M).molecule.1,
          actualSingleOrbitTensorRow M two supported permutation hd positive tau fA phase) /
          ((definition537Definition511FParticleCount cls - 1).factorial : ℝ) := by
  have count : M.1.data.layers.nonrootLineNumber =
      definition537Definition511FParticleCount cls - 1 := by
    rw [← sameClass, definition537Definition511FParticleCount_mk]
    have original := definition514ExactFAtRoot_nonrootLineNumber_eq_particle_sub_rootCard
      (singleAllMarked M).molecule
    change M.1.data.layers.nonrootLineNumber =
      M.1.data.incidence.particleLineNumber - (Finset.Icc 1 1).card at original
    simpa only [Finset.Icc_self, Finset.card_singleton] using original
  filter_upwards [ae_actualSingleClassOrbitScalar_readback cls M sameClass two hd positive tau fA]
    with phase equal
  rw [equal, actualSingleRepresentativeOrbitScalar_eq_average M two supported, count]

private theorem single_phase_preserving
    {Q : Finset ℕ} (M : Definition57ExactFAtRoot parameters ell Q) (Hprev : Finset ℕ)
    (root : Definition514SingleRoot M Hprev) (d : ℕ) :
    MeasurePreserving (fun phase : PhasePoint d =>
      (fun _ : RootLine (definition514SingleComponent M Hprev root).data.layers => phase)) := by
  let chart := definition514SingleRootPhaseMeasurableEquiv M Hprev d root
  have preserving :=
    (measurePreserving_definition514SingleRootPhaseMeasurableEquiv M Hprev d root).symm chart
  have constant : (chart.symm : PhasePoint d →
      MoleculeRootConfiguration d (definition514SingleComponent M Hprev root).data) =
      fun phase _ => phase := by
    funext phase
    apply chart.injective
    rw [chart.apply_symm_apply]
    exact (definition514SingleRootPhaseMeasurableEquiv_apply M Hprev d root (fun _ => phase)).symm
  rw [constant] at preserving
  exact preserving

private theorem ae_phase_rows
    {d : ℕ} {first second : MoleculeData} (iso : MoleculeDataIso first second)
    (firstRow : MoleculeRootConfiguration d first → ℝ)
    (secondRow : MoleculeRootConfiguration d second → ℝ)
    (preserving : MeasurePreserving
      (fun phase : PhasePoint d => (fun _ : RootLine first.layers => phase)))
    (natural : ∀ᵐ point : MoleculeRootConfiguration d second ∂volume,
      firstRow (iso.rootConfigurationMeasurableEquiv d point) = secondRow point) :
    ∀ᵐ phase : PhasePoint d ∂volume,
      firstRow (fun _ => phase) = secondRow (fun _ => phase) := by
  let rootMap := iso.rootConfigurationMeasurableEquiv d
  have originalRoots := ((iso.measurePreserving_rootConfigurationMeasurableEquiv d).symm rootMap).quasiMeasurePreserving.ae natural
  filter_upwards [preserving.quasiMeasurePreserving.ae originalRoots] with phase equal
  have inverseConstant : rootMap.symm (fun _ => phase) = fun _ => phase := by
    apply rootMap.injective
    rw [rootMap.apply_symm_apply]
    funext line
    exact (iso.rootConfigurationMeasurableEquiv_apply d (fun _ => phase) line).symm
  change firstRow (rootMap (rootMap.symm (fun _ => phase))) = secondRow (rootMap.symm (fun _ => phase)) at equal
  rw [rootMap.apply_symm_apply, inverseConstant] at equal
  exact equal

section ActualRow

variable {N s : ℕ} {fits : s ≤ N}
  (split : Definition510Equation525526PhysicalSplitBoundary N ell s parameters fits)
  (small : (definition510RootedTruncatedPenroseData (retainedBaseOriginal split) fits).AllRootComponentsSmall
    parameters.Lambda split.source.2.1.1)
  (Hprev : Finset ℕ)
  (roots : Definition510Equation525PhysicalSourceHasPaperRoots split.source)
  (root : Definition514SingleRoot ((canonicalSourceSplit split).retainedOwnerMolecule small) Hprev)

private abbrev sourceSingle := definition514SingleComponent
  ((canonicalSourceSplit split).retainedOwnerMolecule small) Hprev root

private def actualSourceTensorRow
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (fA : PhasePoint d → ℝ) (phase : PhasePoint d) : ℝ :=
  associatedIntegralEpsilonFactor d (sourceSingle split small Hprev root).data epsilon *
    ∫ nonroot : MoleculeNonrootConfiguration d (sourceSingle split small Hprev root).data,
      markedActualNativeLocalOperator split small Hprev roots hd positive tau (some root)
        (fun initial => ∏ line : (sourceSingle split small Hprev root).data.incidence.Line, fA (initial line.val))
        (assembleMoleculeConfiguration
          (MoleculeDataIso.canonicalNormalizedLineLabeling (sourceSingle split small Hprev root).data)
          ((fun _ => phase), nonroot))

private theorem ae_actual_single_presented
    {marked : Definition514MarkedExactFAtRoot parameters ell (Finset.Icc 1 1)}
    {two : 2 ≤ parameters.Lambda}
    (presentation : ActualMarkedScalarPresentation marked two)
    (iso : MoleculeDataIso marked.molecule.1.data (sourceSingle split small Hprev root).data)
    (order : ∀ first second : marked.molecule.1.data.incidence.Line,
      (sourceSingle split small Hprev root).labels (iso.incidenceIso.lineEquiv first) <
          (sourceSingle split small Hprev root).labels (iso.incidenceIso.lineEquiv second) ↔
        marked.molecule.1.labels first < marked.molecule.1.labels second)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (fA : PhasePoint d → ℝ) :
    ∀ᵐ phase : PhasePoint d ∂volume,
      associatedIntegralEpsilonFactor d (sourceSingle split small Hprev root).data epsilon *
          (∫ nonroot : MoleculeNonrootConfiguration d (sourceSingle split small Hprev root).data,
            markedActualNativeLocalOperator split small Hprev roots hd positive tau (some root)
              (fun initial => ∏ line : (sourceSingle split small Hprev root).data.incidence.Line, fA (initial line.val))
              (assembleMoleculeConfiguration
                (MoleculeDataIso.canonicalNormalizedLineLabeling (sourceSingle split small Hprev root).data)
                ((fun _ => phase), nonroot))) =
        presentedTensorRow presentation hd positive tau fA phase := by
  let targetSplit := actualRealizedPairSplit two presentation.pair
  let targetRoots := actualRealizedPairSplit_hasPaperRoots two presentation.pair
  let map : MoleculeDataIso (sourceSingle split small Hprev root).data
      presentation.markedNone.molecule.1.data := iso.symm.trans presentation.noneIso.dataIso
  have mapOrder (first second : (sourceSingle split small Hprev root).data.incidence.Line) :
      presentation.markedNone.molecule.1.labels (map.incidenceIso.lineEquiv first) <
          presentation.markedNone.molecule.1.labels (map.incidenceIso.lineEquiv second) ↔
        (sourceSingle split small Hprev root).labels first < (sourceSingle split small Hprev root).labels second := by
    have targetOrder := presentation.order (iso.incidenceIso.lineEquiv.symm first)
      (iso.incidenceIso.lineEquiv.symm second)
    have originalOrder := order (iso.incidenceIso.lineEquiv.symm first) (iso.incidenceIso.lineEquiv.symm second)
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at originalOrder
    exact targetOrder.trans originalOrder.symm
  let density := fun initial : Configuration d (sourceSingle split small Hprev root).data.incidence.lineCount =>
    ∏ line : (sourceSingle split small Hprev root).data.incidence.Line, fA (initial line.val)
  let targetDensity := fun initial : Configuration d presentation.markedNone.molecule.1.data.incidence.lineCount =>
    ∏ line : presentation.markedNone.molecule.1.data.incidence.Line, fA (initial line.val)
  have input : (fun initial => density (map.configurationEquiv d initial)) =
      targetDensity := by
    funext initial
    apply Fintype.prod_equiv map.incidenceIso.lineEquiv
    intro line
    apply congrArg fA
    change initial (map.incidenceIso.lineEquiv (Identity.equivFin.symm line.val)).val =
      initial (map.incidenceIso.lineEquiv line).val
    exact congrArg (fun oldLine => initial (map.incidenceIso.lineEquiv oldLine).val)
      (Identity.equivFin.symm_apply_apply line)
  let firstRow : MoleculeRootConfiguration d (sourceSingle split small Hprev root).data → ℝ := fun point =>
    associatedIntegralEpsilonFactor d (sourceSingle split small Hprev root).data epsilon *
      ∫ nonroot : MoleculeNonrootConfiguration d (sourceSingle split small Hprev root).data,
        markedActualNativeLocalOperator split small Hprev roots hd positive tau (some root) density
          (assembleMoleculeConfiguration
            (MoleculeDataIso.canonicalNormalizedLineLabeling (sourceSingle split small Hprev root).data)
            (point, nonroot))
  let secondRow : MoleculeRootConfiguration d presentation.markedNone.molecule.1.data → ℝ := fun point =>
    associatedIntegralEpsilonFactor d presentation.markedNone.molecule.1.data epsilon *
      ∫ nonroot : MoleculeNonrootConfiguration d presentation.markedNone.molecule.1.data,
        markedActualNativeLocalOperator targetSplit presentation.small presentation.markedNone.previousLabels
          targetRoots hd positive tau none targetDensity
          (assembleMoleculeConfiguration
            (MoleculeDataIso.canonicalNormalizedLineLabeling presentation.markedNone.molecule.1.data)
            (point, nonroot))
  have native : ∀ᵐ point : MoleculeRootConfiguration d presentation.markedNone.molecule.1.data ∂volume,
      firstRow (map.rootConfigurationMeasurableEquiv d point) = secondRow point := by
    have law := ae_markedActualRootIntegral_ordered (first := split) (second := targetSplit)
      small presentation.small Hprev presentation.markedNone.previousLabels roots targetRoots
      (some root) none map mapOrder hd positive tau density
    erw [input] at law
    exact law
  exact ae_phase_rows map firstRow secondRow
    (single_phase_preserving ((canonicalSourceSplit split).retainedOwnerMolecule small) Hprev root d) native

/-- An actual discarded component is the corresponding complete single
orbit slot. The only comparison inputs are the actual molecule-data map
and its full label order, precisely the primitives produced by
`section5Equation561SingleOrbitDataIso` and its `lt_iff` theorem. -/
theorem ae_actualSingleOrbitTensorRow_readback
    (M : Definition57ExactF parameters ell 1) (two : 2 ≤ parameters.Lambda)
    (supported : M.1.data.IsFull ∧ M.1.data.incidence.linkCount = 0)
    (permutation : NonrootLinePermutation (singleNormal M).molecule.1)
    (iso : MoleculeDataIso (singleOrbitMarked M permutation).molecule.1.data
      (sourceSingle split small Hprev root).data)
    (order : ∀ first second : (singleOrbitMarked M permutation).molecule.1.data.incidence.Line,
      (sourceSingle split small Hprev root).labels (iso.incidenceIso.lineEquiv first) <
          (sourceSingle split small Hprev root).labels (iso.incidenceIso.lineEquiv second) ↔
        (singleOrbitMarked M permutation).molecule.1.labels first <
          (singleOrbitMarked M permutation).molecule.1.labels second)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (fA : PhasePoint d → ℝ) :
    ∀ᵐ phase : PhasePoint d ∂volume,
      associatedIntegralEpsilonFactor d (sourceSingle split small Hprev root).data epsilon *
          (∫ nonroot : MoleculeNonrootConfiguration d (sourceSingle split small Hprev root).data,
            markedActualNativeLocalOperator split small Hprev roots hd positive tau (some root)
              (fun initial => ∏ line : (sourceSingle split small Hprev root).data.incidence.Line, fA (initial line.val))
              (assembleMoleculeConfiguration
                (MoleculeDataIso.canonicalNormalizedLineLabeling (sourceSingle split small Hprev root).data)
                ((fun _ => phase), nonroot))) =
        actualSingleOrbitTensorRow M two supported permutation hd positive tau fA phase := by
  exact ae_actual_single_presented split small Hprev roots root
    (singleOrbitPresentation M two supported permutation) iso order hd positive tau fA

end ActualRow

/-- Finite AE collection of the genuine actual single rows gives the
ORIGINAL single-class scalar. Every original nonroot permutation and the
printed q! remain; the premises concern only actual parts and their
ordered data maps, not equality of weights, outputs, or integrals. -/
theorem ae_actualSingleClassOrbitScalar_eq_actualAverage
    (cls : Definition511T parameters ell)
    (M : Definition57ExactF parameters ell 1)
    (sameClass : definition511FClass parameters ell 1 M = cls)
    (two : 2 ≤ parameters.Lambda)
    (supported : M.1.data.IsFull ∧ M.1.data.incidence.linkCount = 0)
    {N s : ℕ} {fits : s ≤ N}
    (split : ∀ _ : NonrootLinePermutation (singleNormal M).molecule.1,
      Definition510Equation525526PhysicalSplitBoundary N ell s parameters fits)
    (small : ∀ permutation,
      (definition510RootedTruncatedPenroseData (retainedBaseOriginal (split permutation)) fits).AllRootComponentsSmall
        parameters.Lambda (split permutation).source.2.1.1)
    (previous : NonrootLinePermutation (singleNormal M).molecule.1 → Finset ℕ)
    (roots : ∀ permutation, Definition510Equation525PhysicalSourceHasPaperRoots (split permutation).source)
    (root : ∀ permutation, Definition514SingleRoot
      ((canonicalSourceSplit (split permutation)).retainedOwnerMolecule (small permutation)) (previous permutation))
    (iso : ∀ permutation, MoleculeDataIso (singleOrbitMarked M permutation).molecule.1.data
      (sourceSingle (split permutation) (small permutation) (previous permutation) (root permutation)).data)
    (order : ∀ permutation first second,
      (sourceSingle (split permutation) (small permutation) (previous permutation) (root permutation)).labels
          ((iso permutation).incidenceIso.lineEquiv first) <
        (sourceSingle (split permutation) (small permutation) (previous permutation) (root permutation)).labels
          ((iso permutation).incidenceIso.lineEquiv second) ↔
        (singleOrbitMarked M permutation).molecule.1.labels first <
          (singleOrbitMarked M permutation).molecule.1.labels second)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (fA : PhasePoint d → ℝ) :
    ∀ᵐ phase : PhasePoint d ∂volume,
      actualSingleClassOrbitScalar cls two hd positive tau fA phase =
        (∑ permutation : NonrootLinePermutation (singleNormal M).molecule.1,
          actualSourceTensorRow (split permutation) (small permutation) (previous permutation)
            (roots permutation) (root permutation) hd positive tau fA phase) /
          ((definition537Definition511FParticleCount cls - 1).factorial : ℝ) := by
  have rows := ae_all_iff.mpr (fun permutation : NonrootLinePermutation (singleNormal M).molecule.1 =>
    ae_actualSingleOrbitTensorRow_readback (split permutation) (small permutation) (previous permutation)
      (roots permutation) (root permutation) M two supported permutation (iso permutation) (order permutation)
      hd positive tau fA)
  filter_upwards [ae_actualSingleClassOrbitScalar_eq_average cls M sameClass two supported hd positive tau fA, rows]
    with phase average equal
  rw [average]
  apply congrArg (fun numerator : ℝ => numerator /
    ((definition537Definition511FParticleCount cls - 1).factorial : ℝ))
  apply Finset.sum_congr rfl
  intro permutation _
  exact (equal permutation).symm

end

end Boltzmann.HardSphere.Section5ActualAE.Topological
