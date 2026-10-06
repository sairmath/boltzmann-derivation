module

public import Boltzmann.HardSphere.Section5ActualRetainedOrbitRow
public import Boltzmann.HardSphere.Section5ActualSingleOrbitScalar
public import Boltzmann.HardSphere.Section5Equation561SingleOrbitOrder

/-!
# Actual single factors at the original allocation permutations

The independent single representative and its original T class are kept.
The complete Q-normalized tensor orbit is reindexed to the representative
used by the actual allocation. The existing single-component decoder and
the actual whole physical map construct the ordered map to each genuine
single part. Its full signed native integral is then read by the existing
single scalar consumer. No covariance, single integral, or product identity
is a hypothesis. All marking is auxiliary to the tensor presentation.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5ActualAE.Topological

open Classical MeasureTheory Boltzmann.Molecule
open Definition514MarkedExactFAtRootIso
open scoped BigOperators

noncomputable section

private theorem linkCount_eq {first second : MoleculeData} (iso : MoleculeDataIso first second) :
    first.incidence.linkCount = second.incidence.linkCount := by
  simpa using Fintype.card_congr iso.incidenceIso.linkEquiv

private theorem order_of_labels {first second : LabeledMolecule}
    (iso : MoleculeDataIso first.data second.data)
    (labels : ∀ line, second.labels (iso.incidenceIso.lineEquiv line) = first.labels line)
    (a b : first.data.incidence.Line) :
    second.labels (iso.incidenceIso.lineEquiv a) < second.labels (iso.incidenceIso.lineEquiv b) ↔
      first.labels a < first.labels b := by
  rw [labels, labels]

private theorem trans_order {first middle last : LabeledMolecule}
    (left : MoleculeDataIso first.data middle.data) (right : MoleculeDataIso middle.data last.data)
    (leftOrder : ∀ a b, middle.labels (left.incidenceIso.lineEquiv a) <
      middle.labels (left.incidenceIso.lineEquiv b) ↔ first.labels a < first.labels b)
    (rightOrder : ∀ a b, last.labels (right.incidenceIso.lineEquiv a) <
      last.labels (right.incidenceIso.lineEquiv b) ↔ middle.labels a < middle.labels b)
    (a b : first.data.incidence.Line) :
    last.labels ((left.trans right).incidenceIso.lineEquiv a) <
        last.labels ((left.trans right).incidenceIso.lineEquiv b) ↔ first.labels a < first.labels b :=
  (rightOrder (left.incidenceIso.lineEquiv a) (left.incidenceIso.lineEquiv b)).trans (leftOrder a b)

private def allMarked {parameters : Definition57Parameters} {ell : ℕ}
    (M : Definition57ExactF parameters ell 1) :
    Definition514MarkedExactFAtRoot parameters ell (Finset.Icc 1 1) where
  molecule := ⟨M.1, (definition57ExactIsFRepresentativeAtRoot_Icc_iff parameters ell 1 M.1).mpr M.2⟩
  previousLabels := M.1.labels.labelSet
  previousLabels_subset := Finset.Subset.refl _

private abbrev normalized {parameters : Definition57Parameters} {ell : ℕ}
    (M : Definition57ExactF parameters ell 1) :=
  definition514QNormalizedMarkedExactFAtRoot (allMarked M)

private def normalizationOrbitEquiv {parameters : Definition57Parameters} {ell : ℕ}
    (M : Definition57ExactF parameters ell 1) (normal : Definition514QNormalizedLabelSet (allMarked M)) :
    NonrootLinePermutation (normalized M).molecule.1 ≃ NonrootLinePermutation M.1 :=
  (definition514QNormalizationMarkedIso (allMarked M)).symm.normalizedOrbitEquiv
    (definition514QNormalizedMarkedExactFAtRoot_isNormalized (allMarked M)) normal

private def normalizationTermPhysical {parameters : Definition57Parameters} {ell : ℕ}
    (M : Definition57ExactF parameters ell 1) (normal : Definition514QNormalizedLabelSet (allMarked M))
    (permutation : NonrootLinePermutation M.1) :
    PhysicalLabeledMoleculeIso
      (definition514MarkedRelabelByNonrootPermutation (normalized M)
        ((normalizationOrbitEquiv M normal).symm permutation)).molecule.1
      (M.1.relabelByNonrootPermutation permutation) := by
  have physical := (definition514QNormalizationMarkedIso (allMarked M)).symm.normalizedOrbitTermPhysicalIso
    (definition514QNormalizedMarkedExactFAtRoot_isNormalized (allMarked M)) normal
    ((normalizationOrbitEquiv M normal).symm permutation)
  change PhysicalLabeledMoleculeIso _
    (M.1.relabelByNonrootPermutation
      (normalizationOrbitEquiv M normal ((normalizationOrbitEquiv M normal).symm permutation))) at physical
  simpa only [Equiv.apply_symm_apply] using physical

variable {parameters : Definition57Parameters} {ell s : ℕ}
  {choice : Definition514Equation561IndependentClassChoice parameters ell (Finset.Icc 1 s)}
  (realization : Definition514Equation561IndependentRHSRealization
    (definition514Equation561IndependentRHSOfClassChoice choice))

private abbrev ordered := definition514Equation561OrderPreservingIndependentRHSRealization realization
private abbrev assembly := definition514Equation561ActualPermutationRobustReconstruction (ordered realization)
private abbrev AssemblyRoot := Definition514SingleRoot (assembly realization).ambient.molecule
  (assembly realization).ambient.previousLabels
private abbrev representative (root : Definition514Equation561DiscardedRoot choice) :=
  (ordered realization).singleRepresentatives root

private theorem representative_normalized (root : Definition514Equation561DiscardedRoot choice) :
    Definition514QNormalizedLabelSet (allMarked (representative realization root)) :=
  definition514Equation561OrderPreservingIndependentRHSRealization_isNormalized realization (some root)

private theorem single_supported_at
    (full : (assembly realization).ambient.molecule.1.data.IsFull)
    (noLinks : (assembly realization).ambient.molecule.1.data.incidence.linkCount = 0)
    (root : AssemblyRoot realization) :
    (representative realization ((assembly realization).discardedRootEquiv root)).1.data.IsFull ∧
      (representative realization ((assembly realization).discardedRootEquiv root)).1.data.incidence.linkCount = 0 := by
  let physical := definition514Equation561AssembledSingleComponentPhysicalIso (ordered realization) root
  have componentFull := definition514ComponentPart_isFull (assembly realization).ambient.molecule
    (assembly realization).ambient.previousLabels full (some root)
  have componentNoLinks := (definition514ActualComponentRestriction (assembly realization).ambient.molecule
    (assembly realization).ambient.previousLabels (some root)).target_linkCount_eq_zero_of_source noLinks
  have links : (representative realization ((assembly realization).discardedRootEquiv root)).1.data.incidence.linkCount =
      (definition514SingleComponent (assembly realization).ambient.molecule
        (assembly realization).ambient.previousLabels root).data.incidence.linkCount := by
    exact linkCount_eq physical.dataIso
  exact ⟨physical.dataIso.isFull_iff.mp componentFull, links.trans componentNoLinks⟩

private theorem single_supported
    (full : (assembly realization).ambient.molecule.1.data.IsFull)
    (noLinks : (assembly realization).ambient.molecule.1.data.incidence.linkCount = 0)
    (root : Definition514Equation561DiscardedRoot choice) :
    (representative realization root).1.data.IsFull ∧
      (representative realization root).1.data.incidence.linkCount = 0 := by
  simpa only [Equiv.apply_symm_apply] using
    single_supported_at realization full noLinks ((assembly realization).discardedRootEquiv.symm root)

/-- The original allocated single slot, reindexed from the complete actual
tensor orbit. Its index is exactly the component-permutation type accepted
by the existing nonconstant allocation sum. -/
def actualAllocatedSingleOrbitTerm
    (two : 2 ≤ parameters.Lambda)
    (full : (assembly realization).ambient.molecule.1.data.IsFull)
    (noLinks : (assembly realization).ambient.molecule.1.data.incidence.linkCount = 0)
    (root : Definition514Equation561DiscardedRoot choice)
    (permutation : Definition514Equation561RealizedComponentPermutation (ordered realization) (some root))
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (fA : PhasePoint d → ℝ) : PhasePoint d → ℝ :=
  actualSingleOrbitTensorRow (representative realization root) two
    (single_supported realization full noLinks root)
    ((normalizationOrbitEquiv (representative realization root)
      (representative_normalized realization root)).symm permutation) hd positive tau fA

/-- Every nonconstant allocated single slot contributes to the original
T-class scalar, with the same single nonroot factorial. Normalization only
reindexes the complete orbit; individual terms are not asserted constant. -/
theorem ae_actualAllocatedSingleOrbitTerm_average
    (two : 2 ≤ parameters.Lambda)
    (full : (assembly realization).ambient.molecule.1.data.IsFull)
    (noLinks : (assembly realization).ambient.molecule.1.data.incidence.linkCount = 0)
    (root : Definition514Equation561DiscardedRoot choice)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (fA : PhasePoint d → ℝ) :
    ∀ᵐ phase : PhasePoint d ∂volume,
      (∑ permutation, actualAllocatedSingleOrbitTerm realization two full noLinks root permutation
          hd positive tau fA phase) /
          ((definition514Equation561RealizedMarkedComponent (ordered realization) (some root)
            ).molecule.1.data.layers.nonrootLineNumber.factorial : ℝ) =
        actualSingleClassOrbitScalar (choice.singleClasses root) two hd positive tau fA phase := by
  have count : (representative realization root).1.data.layers.nonrootLineNumber =
      definition537Definition511FParticleCount (choice.singleClasses root) - 1 := by
    have sameClass : definition511FClass parameters ell 1 (representative realization root) =
        choice.singleClasses root := (ordered realization).singleClass_eq root
    rw [← sameClass, definition537Definition511FParticleCount_mk]
    have original := definition514ExactFAtRoot_nonrootLineNumber_eq_particle_sub_rootCard
      (allMarked (representative realization root)).molecule
    change (representative realization root).1.data.layers.nonrootLineNumber =
      (representative realization root).1.data.incidence.particleLineNumber - (Finset.Icc 1 1).card at original
    simpa only [Finset.Icc_self, Finset.card_singleton] using original
  have average := ae_actualSingleClassOrbitScalar_eq_average (choice.singleClasses root)
    (representative realization root) ((ordered realization).singleClass_eq root) two
    (single_supported realization full noLinks root) hd positive tau fA
  filter_upwards [average] with phase equal
  rw [equal]
  change (∑ permutation, actualAllocatedSingleOrbitTerm realization two full noLinks root permutation
    hd positive tau fA phase) / ((representative realization root).1.data.layers.nonrootLineNumber.factorial : ℝ) = _
  rw [count]
  apply congrArg (fun value : ℝ => value /
    ((definition537Definition511FParticleCount (choice.singleClasses root) - 1).factorial : ℝ))
  exact (normalizationOrbitEquiv (representative realization root)
    (representative_normalized realization root)).symm.sum_comp
      (fun permutation => actualSingleOrbitTensorRow (representative realization root) two
        (single_supported realization full noLinks root) permutation hd positive tau fA phase)

variable (permutation : NonrootLinePermutation (assembly realization).ambient.molecule.1)

private abbrev ambientOrbit := definition514MarkedRelabelByNonrootPermutation
  (assembly realization).ambient permutation

namespace ActualRetainedAllocatedOrbitRow

variable {realization permutation} {two : 2 ≤ parameters.Lambda}
  (row : ActualRetainedAllocatedOrbitRow realization permutation two)

private abbrev split := actualRealizedPairSplit two row.pair
private abbrev roots := actualRealizedPairSplit_hasPaperRoots two row.pair
private abbrev owner := (canonicalSourceSplit row.split).retainedOwnerMolecule row.small
private theorem previousSubset : (ambientOrbit realization permutation).previousLabels ⊆
    row.owner.1.labels.labelSet := by
  rw [row.wholeIso.labelSet_eq]
  exact (ambientOrbit realization permutation).previousLabels_subset
private abbrev actualMarked := markedActualInputMolecule row.split row.small
  (ambientOrbit realization permutation).previousLabels row.previousSubset
private def wholeMarkedIso : Definition514MarkedExactFAtRootIso
    (ambientOrbit realization permutation) row.actualMarked where
  moleculeIso := row.wholeIso.toLabeledMoleculeIso
  previous_mem_map line := by
    change row.owner.1.labels (row.wholeIso.dataIso.incidenceIso.lineEquiv line) ∈
      (ambientOrbit realization permutation).previousLabels ↔ _
    rw [row.wholeIso.label_map]

private abbrev ambientRoot (root : AssemblyRoot realization) :=
  (definition514MarkedRelabelByNonrootPermutationIso (assembly realization).ambient permutation).singleRootEquiv root

/-- The actual single index is produced by the original ambient relabeling
and the genuine whole marked map, rather than supplied separately. -/
def allocatedSingleRoot (root : AssemblyRoot realization) :
    Definition514SingleRoot row.owner (ambientOrbit realization permutation).previousLabels :=
  row.wholeMarkedIso.singleRootEquiv (ambientRoot (realization := realization) (permutation := permutation) root)

private theorem singleRestriction_label (root : AssemblyRoot realization)
    (line : (definition514SingleComponent (ambientOrbit realization permutation).molecule
      (ambientOrbit realization permutation).previousLabels (ambientRoot (realization := realization) (permutation := permutation) root)).data.incidence.Line) :
    (definition514SingleComponent row.owner (ambientOrbit realization permutation).previousLabels
      (row.allocatedSingleRoot root)).labels
        ((row.wholeMarkedIso.singleComponentRestrictionIso (ambientRoot (realization := realization) (permutation := permutation) root)).dataIso.incidenceIso.lineEquiv line) =
      (definition514SingleComponent (ambientOrbit realization permutation).molecule
        (ambientOrbit realization permutation).previousLabels (ambientRoot (realization := realization) (permutation := permutation) root)).labels line := by
  have decoder := row.wholeMarkedIso.componentLineFamilyEquiv_decoder ⟨some (ambientRoot (realization := realization) (permutation := permutation) root), line⟩
  rw [row.wholeMarkedIso.componentLineFamilyEquiv_some (ambientRoot (realization := realization) (permutation := permutation) root) line] at decoder
  have sourceLabel := definition514ComponentLineEmbedding_label (ambientOrbit realization permutation).molecule
    (ambientOrbit realization permutation).previousLabels (some (ambientRoot (realization := realization) (permutation := permutation) root)) line
  have targetLabel := definition514ComponentLineEmbedding_label row.actualMarked.molecule
    row.actualMarked.previousLabels (some (row.allocatedSingleRoot root))
    ((row.wholeMarkedIso.singleComponentRestrictionIso (ambientRoot (realization := realization) (permutation := permutation) root)).dataIso.incidenceIso.lineEquiv line)
  exact targetLabel.symm.trans
    ((congrArg row.actualMarked.molecule.1.labels decoder).trans
      ((row.wholeIso.label_map _).trans sourceLabel))

private abbrev componentPermutation (root : AssemblyRoot realization) :=
  (definition514Equation561ConstructedAmbientAllocatedPermutationEquiv
    (assembly realization) permutation).2 (some ((assembly realization).discardedRootEquiv root))
private abbrev encodedSingle (root : AssemblyRoot realization) : LabeledMolecule :=
  (representative realization ((assembly realization).discardedRootEquiv root)).1.relabelByNonrootPermutation
    (componentPermutation (realization := realization) (permutation := permutation) root)
private abbrev ambientSingle (root : AssemblyRoot realization) : LabeledMolecule :=
  definition514SingleComponent (ambientOrbit realization permutation).molecule
    (ambientOrbit realization permutation).previousLabels (ambientRoot (realization := realization) (permutation := permutation) root)
private abbrev actualSingle (root : AssemblyRoot realization) :=
  definition514SingleComponent row.owner (ambientOrbit realization permutation).previousLabels
    (row.allocatedSingleRoot root)

private def encodedAmbientIso (root : AssemblyRoot realization) :
    MoleculeDataIso
      (representative realization ((assembly realization).discardedRootEquiv root)).1.data
      (ambientSingle (realization := realization) (permutation := permutation) root).data :=
  section5Equation561SingleOrbitDataIso (ordered realization) permutation root

private theorem encodedAmbient_order (root : AssemblyRoot realization)
    (first second : (representative realization ((assembly realization).discardedRootEquiv root)).1.data.incidence.Line) :
    let source := encodedSingle (realization := realization) (permutation := permutation) root
    let target := ambientSingle (realization := realization) (permutation := permutation) root
    let dataIso := encodedAmbientIso (realization := realization) (permutation := permutation) root
    target.labels (dataIso.incidenceIso.lineEquiv first) <
        target.labels (dataIso.incidenceIso.lineEquiv second) ↔
      source.labels first < source.labels second := by
  have firstLabel := section5Equation561SingleOrbitDataIso_label
    (ordered realization) permutation root first
  have secondLabel := section5Equation561SingleOrbitDataIso_label
    (ordered realization) permutation root second
  have comparison := section5Equation561ActualSingleRelabeledEmbedding_lt_iff
    choice realization permutation ((assembly realization).discardedRootEquiv root) first second
  exact (iff_of_eq (congrArg₂ (fun a b : ℕ => a < b) firstLabel secondLabel)).trans comparison

private def encodedSingleIso (root : AssemblyRoot realization) :
    MoleculeDataIso
      (representative realization ((assembly realization).discardedRootEquiv root)).1.data
      (row.actualSingle root).data :=
  (encodedAmbientIso (realization := realization) (permutation := permutation) root).trans
    (row.wholeMarkedIso.singleComponentRestrictionIso (ambientRoot (realization := realization) (permutation := permutation) root)).dataIso

private theorem encodedSingleIso_line (root : AssemblyRoot realization)
    (line : (representative realization ((assembly realization).discardedRootEquiv root)).1.data.incidence.Line) :
    (encodedSingleIso (realization := realization) (permutation := permutation) row root).incidenceIso.lineEquiv line =
      (row.wholeMarkedIso.singleComponentRestrictionIso
        (ambientRoot (realization := realization) (permutation := permutation) root)).dataIso.incidenceIso.lineEquiv
        ((encodedAmbientIso (realization := realization) (permutation := permutation) root).incidenceIso.lineEquiv line) := by
  exact MoleculeDataIso.trans_incidenceIso_line_apply
    (first := (representative realization ((assembly realization).discardedRootEquiv root)).1.data)
    (second := (ambientSingle (realization := realization) (permutation := permutation) root).data)
    (third := (row.actualSingle root).data)
    (encodedAmbientIso (realization := realization) (permutation := permutation) root)
    (row.wholeMarkedIso.singleComponentRestrictionIso
      (ambientRoot (realization := realization) (permutation := permutation) root)).dataIso line

private theorem encodedSingle_label (root : AssemblyRoot realization)
    (line : (representative realization ((assembly realization).discardedRootEquiv root)).1.data.incidence.Line) :
    (row.actualSingle root).labels
        ((encodedSingleIso (realization := realization) (permutation := permutation) row root).incidenceIso.lineEquiv line) =
      (ambientSingle (realization := realization) (permutation := permutation) root).labels
        ((encodedAmbientIso (realization := realization) (permutation := permutation) root).incidenceIso.lineEquiv line) := by
  rw [encodedSingleIso_line (realization := realization) (permutation := permutation) row root line]
  exact singleRestriction_label (realization := realization) (permutation := permutation) row root
    ((encodedAmbientIso (realization := realization) (permutation := permutation) root).incidenceIso.lineEquiv line)

private theorem encodedSingle_order (root : AssemblyRoot realization)
    (first second : (representative realization ((assembly realization).discardedRootEquiv root)).1.data.incidence.Line) :
    (row.actualSingle root).labels ((row.encodedSingleIso root).incidenceIso.lineEquiv first) <
        (row.actualSingle root).labels ((row.encodedSingleIso root).incidenceIso.lineEquiv second) ↔
      (encodedSingle (realization := realization) (permutation := permutation) root).labels first <
        (encodedSingle (realization := realization) (permutation := permutation) root).labels second := by
  rw [encodedSingle_label (realization := realization) (permutation := permutation) row root first,
    encodedSingle_label (realization := realization) (permutation := permutation) row root second]
  exact encodedAmbient_order (realization := realization) (permutation := permutation) root first second

private abbrev normalPermutation (root : AssemblyRoot realization) :=
  (normalizationOrbitEquiv (representative realization ((assembly realization).discardedRootEquiv root))
    (representative_normalized realization ((assembly realization).discardedRootEquiv root))).symm
      (componentPermutation (realization := realization) (permutation := permutation) root)
private abbrev normalSingle (root : AssemblyRoot realization) :=
  definition514MarkedRelabelByNonrootPermutation
    (normalized (representative realization ((assembly realization).discardedRootEquiv root)))
    (normalPermutation (realization := realization) (permutation := permutation) root)
private def normalSinglePhysical (root : AssemblyRoot realization) :
    PhysicalLabeledMoleculeIso (normalSingle (realization := realization) (permutation := permutation) root).molecule.1 (encodedSingle (realization := realization) (permutation := permutation) root) :=
  normalizationTermPhysical (representative realization ((assembly realization).discardedRootEquiv root))
    (representative_normalized realization ((assembly realization).discardedRootEquiv root))
    (componentPermutation (realization := realization) (permutation := permutation) root)
private def normalSingleIso (root : AssemblyRoot realization) :
    MoleculeDataIso (normalSingle (realization := realization) (permutation := permutation) root).molecule.1.data (row.actualSingle root).data :=
  (normalSinglePhysical (realization := realization) (permutation := permutation) root).dataIso.trans (row.encodedSingleIso root)
private theorem normalSingle_order (root : AssemblyRoot realization)
    (first second : (normalSingle (realization := realization) (permutation := permutation) root).molecule.1.data.incidence.Line) :
    (row.actualSingle root).labels ((row.normalSingleIso root).incidenceIso.lineEquiv first) <
        (row.actualSingle root).labels ((row.normalSingleIso root).incidenceIso.lineEquiv second) ↔
      (normalSingle (realization := realization) (permutation := permutation) root).molecule.1.labels first < (normalSingle (realization := realization) (permutation := permutation) root).molecule.1.labels second := by
  exact trans_order
    (first := (normalSingle (realization := realization) (permutation := permutation) root).molecule.1)
    (middle := (encodedSingle (realization := realization) (permutation := permutation) root))
    (last := row.actualSingle root)
    (normalSinglePhysical (realization := realization) (permutation := permutation) root).dataIso (row.encodedSingleIso root)
    (order_of_labels _ (normalSinglePhysical (realization := realization) (permutation := permutation) root).label_map)
    (row.encodedSingle_order root) first second

/-- The literal single factor in the actual component-product row, at its
one phase point. The input still is the original empty-cumulant (5.42)
input and the native operator retains every signed Penrose factor. -/
def allocatedSingleRootIntegral (root : AssemblyRoot realization)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (fA : PhasePoint d → ℝ) (cumulant : Definition514NormalizedRelabelingCoherentCumulant d)
    (phase : PhasePoint d) : ℝ :=
  associatedIntegralEpsilonFactor d (row.actualSingle root).data epsilon *
    ∫ nonroot : MoleculeNonrootConfiguration d (row.actualSingle root).data,
      markedActualNativeLocalOperator row.split row.small (ambientOrbit realization permutation).previousLabels
        row.roots hd positive tau (some (row.allocatedSingleRoot root))
        (definition514CanonicalMarkedComponentEquation542Input d row.actualMarked fA cumulant
          (some (row.allocatedSingleRoot root)))
        (assembleMoleculeConfiguration
          (MoleculeDataIso.canonicalNormalizedLineLabeling (row.actualSingle root).data)
          ((fun _ => phase), nonroot))

/-- Each genuine actual single integral reads the exact allocated
permutation of the independent single orbit. The ordered map and marking
are constructed above, so neither is an additional comparison hypothesis. -/
theorem ae_allocatedSingleRootIntegral_readback
    (full : (assembly realization).ambient.molecule.1.data.IsFull)
    (noLinks : (assembly realization).ambient.molecule.1.data.incidence.linkCount = 0)
    (root : AssemblyRoot realization)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (fA : PhasePoint d → ℝ) (cumulant : Definition514NormalizedRelabelingCoherentCumulant d) :
    ∀ᵐ phase : PhasePoint d ∂volume,
      row.allocatedSingleRootIntegral root hd positive tau fA cumulant phase =
        actualAllocatedSingleOrbitTerm realization two full noLinks ((assembly realization).discardedRootEquiv root)
          (componentPermutation (realization := realization) (permutation := permutation) root) hd positive tau fA phase := by
  have law := ae_actualSingleOrbitTensorRow_readback row.split row.small
    (ambientOrbit realization permutation).previousLabels row.roots (row.allocatedSingleRoot root)
    (representative realization ((assembly realization).discardedRootEquiv root)) two
    (single_supported realization full noLinks ((assembly realization).discardedRootEquiv root))
    (normalPermutation (realization := realization) (permutation := permutation) root) (row.normalSingleIso root) (row.normalSingle_order root) hd positive tau fA
  have input : definition514CanonicalMarkedComponentEquation542Input d row.actualMarked fA cumulant
      (some (row.allocatedSingleRoot root)) =
      fun initial => ∏ line : (row.actualSingle root).data.incidence.Line, fA (initial line.val) := by
    funext initial
    exact definition514CanonicalMarkedComponentEquation542Input_some_eq_tensor d row.actualMarked
      fA cumulant (row.allocatedSingleRoot root) initial
  filter_upwards [law] with phase equal
  unfold allocatedSingleRootIntegral
  rw [input]
  exact equal

end ActualRetainedAllocatedOrbitRow

end

end Boltzmann.HardSphere.Section5ActualAE.Topological
