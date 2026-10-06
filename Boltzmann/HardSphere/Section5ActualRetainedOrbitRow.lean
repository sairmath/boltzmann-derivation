module

public import Boltzmann.HardSphere.Section5ActualMarkedOrbitScalar
public import Boltzmann.HardSphere.Section5Equation561RetainedOrbitOrder
public import Boltzmann.HardSphere.Section5Equation561NonconstantSums
public import Boltzmann.HardSphere.Definition514FullAssociatedCoordinates

/-!
# The actual retained row at the concrete allocation permutation

The whole relabeled finite assembly is realized by the existing full regular
coverage theorem. Its genuine residual is compared with the independently
chosen retained component at the permutation supplied by the original
allocation encoder. Both the marking and the complete line order are proved
from the existing assembly and component decoder. No equation-(5.15) family
or supplied weight covariance is used.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5ActualAE.Topological

open Classical MeasureTheory Boltzmann.Molecule
open Definition514MarkedExactFAtRootIso
open scoped BigOperators

noncomputable section

private theorem marked_trans_line
    {parameters : Definition57Parameters} {ell : ℕ}
    {first second third : Definition514AnyRootMarkedExactF parameters ell}
    (left : Definition514AnyRootMarkedExactFIso first second)
    (right : Definition514AnyRootMarkedExactFIso second third)
    (line : first.marked.molecule.1.data.incidence.Line) :
    (left.trans right).moleculeIso.dataIso.incidenceIso.lineEquiv line =
      right.moleculeIso.dataIso.incidenceIso.lineEquiv
        (left.moleculeIso.dataIso.incidenceIso.lineEquiv line) := rfl

private theorem composed_order
    {first second third : LabeledMolecule}
    (left : MoleculeDataIso first.data second.data)
    (right : MoleculeDataIso first.data third.data)
    (leftOrder : ∀ a b, second.labels (left.incidenceIso.lineEquiv a) <
      second.labels (left.incidenceIso.lineEquiv b) ↔ first.labels a < first.labels b)
    (rightOrder : ∀ a b, third.labels (right.incidenceIso.lineEquiv a) <
      third.labels (right.incidenceIso.lineEquiv b) ↔ first.labels a < first.labels b)
    (a b : second.data.incidence.Line) :
    third.labels ((left.symm.trans right).incidenceIso.lineEquiv a) <
      third.labels ((left.symm.trans right).incidenceIso.lineEquiv b) ↔
      second.labels a < second.labels b := by
  have source := leftOrder (left.incidenceIso.lineEquiv.symm a) (left.incidenceIso.lineEquiv.symm b)
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at source
  exact (rightOrder (left.incidenceIso.lineEquiv.symm a)
    (left.incidenceIso.lineEquiv.symm b)).trans source.symm

private theorem composed_configuration
    {first second third : MoleculeData}
    (left : MoleculeDataIso first second) (right : MoleculeDataIso first third)
    {d : ℕ} (initial : Configuration d third.incidence.lineCount) :
    left.configurationEquiv d ((left.symm.trans right).configurationEquiv d initial) =
      right.configurationEquiv d initial := by
  funext index
  let line : first.incidence.Line := Identity.equivFin.symm index
  change initial ((left.symm.trans right).incidenceIso.lineEquiv
      (Identity.equivFin.symm (left.incidenceIso.lineEquiv line).val)).val =
    initial (right.incidenceIso.lineEquiv line).val
  have cancel := Identity.equivFin.symm_apply_apply (left.incidenceIso.lineEquiv line)
  exact (congrArg (fun sourceLine =>
    initial ((left.symm.trans right).incidenceIso.lineEquiv sourceLine).val) cancel).trans (by
    change initial (right.incidenceIso.lineEquiv
        (left.incidenceIso.lineEquiv.symm (left.incidenceIso.lineEquiv line))).val = _
    rw [Equiv.symm_apply_apply])

private def nativeRootRow {d : ℕ} (data : MoleculeData) (epsilon : ℝ)
    (operator : Configuration d data.incidence.lineCount → ℝ)
    (root : MoleculeRootConfiguration d data) : ℝ :=
  associatedIntegralEpsilonFactor d data epsilon *
    ∫ nonroot : MoleculeNonrootConfiguration d data,
      operator (assembleMoleculeConfiguration
        (MoleculeDataIso.canonicalNormalizedLineLabeling data) (root, nonroot))

private theorem ae_flip_readback
    {α β : Type*} [MeasurableSpace α] {μ : Measure α}
    (firstRow : β → ℝ) (secondRow : α → ℝ) (map read : α → β)
    (map_eq : ∀ point, map point = read point)
    (natural : ∀ᵐ point ∂μ, firstRow (map point) = secondRow point) :
    ∀ᵐ point ∂μ, secondRow point = firstRow (read point) :=
  natural.mono (fun point equal => equal.symm.trans (congrArg firstRow (map_eq point)))

private theorem ae_pullback_readback
    {α β γ δ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β}
    (read : α → β) (preserving : MeasurePreserving read μ ν)
    (firstRow : δ → ℝ) (secondRow : β → ℝ)
    (sourceMap : α → γ) (rootMap : β → γ) (inverse : γ → δ)
    (root_eq : ∀ point, rootMap (read point) = sourceMap point)
    (natural : ∀ᵐ point ∂ν, secondRow point = firstRow (inverse (rootMap point))) :
    ∀ᵐ point ∂μ, secondRow (read point) = firstRow (inverse (sourceMap point)) :=
  (preserving.quasiMeasurePreserving.ae natural).mono
    (fun point equal => equal.trans (congrArg (fun root => firstRow (inverse root)) (root_eq point)))

private abbrev actualNoneMolecule
    {N ell s : ℕ} {parameters : Definition57Parameters} {fits : s ≤ N}
    (split : Definition510Equation525526PhysicalSplitBoundary N ell s parameters fits)
    (small : (definition510RootedTruncatedPenroseData (retainedBaseOriginal split) fits).AllRootComponentsSmall
      parameters.Lambda split.source.2.1.1)
    (H : Finset ℕ) :=
  (definition514ActualComponentOneLayerMolecule
    ((canonicalSourceSplit split).retainedOwnerMolecule small) H none).molecule

section NativeRows

variable {N K ell s t : ℕ} {parameters : Definition57Parameters}
  {s_le_N : s ≤ N} {t_le_K : t ≤ K}
  {first : Definition510Equation525526PhysicalSplitBoundary N ell s parameters s_le_N}
  {second : Definition510Equation525526PhysicalSplitBoundary K ell t parameters t_le_K}
  (firstSmall : (definition510RootedTruncatedPenroseData (retainedBaseOriginal first) s_le_N).AllRootComponentsSmall
    parameters.Lambda first.source.2.1.1)
  (secondSmall : (definition510RootedTruncatedPenroseData (retainedBaseOriginal second) t_le_K).AllRootComponentsSmall
    parameters.Lambda second.source.2.1.1)
  (firstH secondH : Finset ℕ)
  (firstRoots : Definition510Equation525PhysicalSourceHasPaperRoots first.source)
  (secondRoots : Definition510Equation525PhysicalSourceHasPaperRoots second.source)

private theorem ae_nativeRootRows
    (iso : MoleculeDataIso (actualNoneMolecule first firstSmall firstH).data
      (actualNoneMolecule second secondSmall secondH).data)
    (order : ∀ a b : (actualNoneMolecule first firstSmall firstH).data.incidence.Line,
      (definition514ActualComponentOneLayerMolecule
        ((canonicalSourceSplit second).retainedOwnerMolecule secondSmall) secondH none).molecule.labels
          (iso.incidenceIso.lineEquiv a) <
        (definition514ActualComponentOneLayerMolecule
          ((canonicalSourceSplit second).retainedOwnerMolecule secondSmall) secondH none).molecule.labels
          (iso.incidenceIso.lineEquiv b) ↔
      (definition514ActualComponentOneLayerMolecule
        ((canonicalSourceSplit first).retainedOwnerMolecule firstSmall) firstH none).molecule.labels a <
        (definition514ActualComponentOneLayerMolecule
          ((canonicalSourceSplit first).retainedOwnerMolecule firstSmall) firstH none).molecule.labels b)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (firstInput : Configuration d (actualNoneMolecule first firstSmall firstH).data.incidence.lineCount → ℝ)
    (secondInput : Configuration d (actualNoneMolecule second secondSmall secondH).data.incidence.lineCount → ℝ)
    (inputs : (fun initial => firstInput (iso.configurationEquiv d initial)) = secondInput) :
    ∀ᵐ root : MoleculeRootConfiguration d (actualNoneMolecule second secondSmall secondH).data ∂volume,
      nativeRootRow (actualNoneMolecule first firstSmall firstH).data epsilon
        (markedActualNativeLocalOperator first firstSmall firstH firstRoots hd positive tau none firstInput)
        (iso.rootConfigurationMeasurableEquiv d root) =
      nativeRootRow (actualNoneMolecule second secondSmall secondH).data epsilon
        (markedActualNativeLocalOperator second secondSmall secondH secondRoots hd positive tau none secondInput)
        root := by
  rw [← inputs]
  exact ae_markedActualRootIntegral_ordered firstSmall secondSmall firstH secondH
    firstRoots secondRoots none none iso order hd positive tau firstInput

end NativeRows

private def presentedRootIntegral
    {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    {marked : Definition514MarkedExactFAtRoot parameters ell Q}
    {two : 2 ≤ parameters.Lambda}
    (presentation : ActualMarkedScalarPresentation marked two)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (fA : PhasePoint d → ℝ) (previous : Definition514MarkedLabelConfiguration d marked → ℝ) :
    MoleculeRootConfiguration d presentation.markedNone.molecule.1.data → ℝ :=
  nativeRootRow presentation.markedNone.molecule.1.data epsilon
    (markedActualNativeLocalOperator (actualRealizedPairSplit two presentation.pair) presentation.small
      presentation.markedNone.previousLabels
      (actualRealizedPairSplit_hasPaperRoots two presentation.pair) hd positive tau none
      (definition514MarkedEquation542Input d presentation.markedNone fA
        (presentation.pullbackCumulant d previous)))

section PresentedNativeRows

variable {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
  {marked : Definition514MarkedExactFAtRoot parameters ell Q} {two : 2 ≤ parameters.Lambda}
  (presentation : ActualMarkedScalarPresentation marked two)
  {N s : ℕ} {fits : s ≤ N}
  (split : Definition510Equation525526PhysicalSplitBoundary N ell s parameters fits)
  (small : (definition510RootedTruncatedPenroseData (retainedBaseOriginal split) fits).AllRootComponentsSmall
    parameters.Lambda split.source.2.1.1)
  (H : Finset ℕ) (roots : Definition510Equation525PhysicalSourceHasPaperRoots split.source)

private theorem ae_presentedRootIntegral_to_none
    (iso : MoleculeDataIso presentation.markedNone.molecule.1.data (actualNoneMolecule split small H).data)
    (order : ∀ a b : presentation.markedNone.molecule.1.data.incidence.Line,
      (actualNoneMolecule split small H).labels (iso.incidenceIso.lineEquiv a) <
        (actualNoneMolecule split small H).labels (iso.incidenceIso.lineEquiv b) ↔
      presentation.markedNone.molecule.1.labels a < presentation.markedNone.molecule.1.labels b)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (fA : PhasePoint d → ℝ) (previous : Definition514MarkedLabelConfiguration d marked → ℝ)
    (density : Configuration d (actualNoneMolecule split small H).data.incidence.lineCount → ℝ)
    (inputs : (fun initial => definition514MarkedEquation542Input d presentation.markedNone fA
      (presentation.pullbackCumulant d previous) (iso.configurationEquiv d initial)) = density) :
    ∀ᵐ root : MoleculeRootConfiguration d (actualNoneMolecule split small H).data ∂volume,
      presentedRootIntegral presentation hd positive tau fA previous
          (iso.rootConfigurationMeasurableEquiv d root) =
        nativeRootRow (actualNoneMolecule split small H).data epsilon
          (markedActualNativeLocalOperator split small H roots hd positive tau none density) root := by
  exact ae_nativeRootRows
    (first := actualRealizedPairSplit two presentation.pair) (second := split)
    presentation.small small presentation.markedNone.previousLabels H
    (actualRealizedPairSplit_hasPaperRoots two presentation.pair) roots iso order hd positive tau
    (definition514MarkedEquation542Input d presentation.markedNone fA
      (presentation.pullbackCumulant d previous)) density inputs

end PresentedNativeRows

variable {parameters : Definition57Parameters} {ell s : ℕ}
  {choice : Definition514Equation561IndependentClassChoice parameters ell (Finset.Icc 1 s)}
  (realization : Definition514Equation561IndependentRHSRealization
    (definition514Equation561IndependentRHSOfClassChoice choice))

private abbrev ordered := definition514Equation561OrderPreservingIndependentRHSRealization realization
private abbrev reconstruction := definition514Equation561ActualPermutationRobustReconstruction
  (ordered realization)

variable (permutation : NonrootLinePermutation (reconstruction realization).ambient.molecule.1)

private abbrev ambientOrbit := definition514MarkedRelabelByNonrootPermutation
  (reconstruction realization).ambient permutation

private abbrev componentOrbit := definition514MarkedRelabelByNonrootPermutation
  (ordered realization).retainedRepresentative.marked
  ((definition514Equation561ConstructedAmbientAllocatedPermutationEquiv
    (reconstruction realization) permutation).2 none)

private theorem roots_fit : s ≤ (ambientOrbit realization permutation).molecule.1.data.incidence.particleLineNumber :=
  rootIndex_le_particleLineNumber_of_rootLabelSet_eq_Icc
    (ambientOrbit realization permutation).molecule.1 s
    (definition57ExactFAtRoot_rootLabelSet_eq (ambientOrbit realization permutation).molecule)

/-- A genuine full split of this very ambient orbit term. Its whole physical
map preserves every label, including the literal original root interval and
the actual previous-label set. -/
structure ActualRetainedAllocatedOrbitRow (two : 2 ≤ parameters.Lambda) where
  pair : ActualFullRealizedPair
    (N := (ambientOrbit realization permutation).molecule.1.data.incidence.particleLineNumber)
    (ell := ell) (s_le_N := roots_fit realization permutation) two
  small : actualRealizedPairIsRegular two pair
  wholeIso : PhysicalLabeledMoleculeIso (ambientOrbit realization permutation).molecule.1
    ((canonicalSourceSplit (actualRealizedPairSplit two pair)).retainedOwnerMolecule small).1

/-- Coverage constructs the actual ambient row from its genuine full/no-link
support branch. There is no externally supplied assembly-to-split oracle. -/
def actualRetainedAllocatedOrbitRow
    (two : 2 ≤ parameters.Lambda)
    (full : (reconstruction realization).ambient.molecule.1.data.IsFull)
    (noLinks : (reconstruction realization).ambient.molecule.1.data.incidence.linkCount = 0) :
    ActualRetainedAllocatedOrbitRow realization permutation two := by
  let marked := ambientOrbit realization permutation
  let left := definition514MarkedOneLayerMolecule marked
  have regular : Definition57ExactIsFRepresentative parameters ell s left.molecule :=
    (definition57ExactIsFRepresentativeAtRoot_Icc_iff _ _ _ _).mp marked.molecule.2
  have normalized : Remark513NormalizedLabelSet marked.molecule.1 := by
    apply (definition514QNormalizedLabelSet_iff_remark513_of_Icc marked).mp
    change ((reconstruction realization).ambient.molecule.1.relabelByNonrootPermutation
      permutation).labels.labelSet = _
    rw [relabelByNonrootPermutation_labelSet]
    exact definition514Equation561CanonicalRHSAssembly_ambient_isNormalized choice (ordered realization)
  have bounded : left.molecule.labels.labelSet ⊆
      Finset.Icc 1 marked.molecule.1.data.incidence.particleLineNumber := by
    rw [show left.molecule.labels.labelSet =
      Finset.Icc 1 marked.molecule.1.data.incidence.particleLineNumber from normalized]
  let existsPair := exists_actualPair_of_full_regular
    (s_le_N := roots_fit realization permutation) two left regular full noLinks bounded
  let pair := Classical.choose existsPair
  let physical := Classical.choice (Classical.choose_spec existsPair)
  let split := actualRealizedPairSplit two pair
  have small : actualRealizedPairIsRegular two pair := by
    apply (sourceRootComponentsSmall_iff_retainedRegular split).mpr
    exact ((physical.trans (actualRealizedPairRetainedPhysicalIso two pair)).physicalExactIsFRepresentative_iff
      parameters ell s).mpr ⟨regular, noLinks⟩
  let roots := actualRealizedPairSplit_hasPaperRoots two pair
  let owner := (canonicalSourceSplit split).realization.retainedPhysicalIsoRetainedWithExternalRoots
    (definition510Equation526PhysicalSplit_retainedRerootStable_of_paperRoots _ roots)
  exact ⟨pair, small, physical.trans owner⟩

namespace ActualRetainedAllocatedOrbitRow

variable {realization permutation} {two : 2 ≤ parameters.Lambda}
  (row : ActualRetainedAllocatedOrbitRow realization permutation two)

private theorem previousSubset : (ambientOrbit realization permutation).previousLabels ⊆
    ((canonicalSourceSplit (actualRealizedPairSplit two row.pair)).retainedOwnerMolecule row.small).1.labels.labelSet := by
  rw [row.wholeIso.labelSet_eq]
  exact (ambientOrbit realization permutation).previousLabels_subset

private abbrev actualMarked := markedActualInputMolecule
  (actualRealizedPairSplit two row.pair) row.small
  (ambientOrbit realization permutation).previousLabels row.previousSubset

/-- The literal marked residual of the constructed actual row. -/
def markedNone := (canonicalRetainedAnyRootMarkedExactF row.actualMarked).marked

private def wholeMarkedIso : Definition514MarkedExactFAtRootIso
    (ambientOrbit realization permutation) row.actualMarked where
  moleculeIso := row.wholeIso.toLabeledMoleculeIso
  previous_mem_map line := by
    change ((canonicalSourceSplit (actualRealizedPairSplit two row.pair)).retainedOwnerMolecule
      row.small).1.labels (row.wholeIso.dataIso.incidenceIso.lineEquiv line) ∈
        (ambientOrbit realization permutation).previousLabels ↔ _
    rw [row.wholeIso.label_map]

private theorem residual_label
    (line : (canonicalRetainedAnyRootMarkedExactF
      (ambientOrbit realization permutation)).marked.molecule.1.data.incidence.Line) :
    (canonicalRetainedAnyRootMarkedExactF row.actualMarked).marked.molecule.1.labels
        (row.wholeMarkedIso.canonicalResidualRestrictionIso.dataIso.incidenceIso.lineEquiv line) =
      (canonicalRetainedAnyRootMarkedExactF
        (ambientOrbit realization permutation)).marked.molecule.1.labels line := by
  have decoder := row.wholeMarkedIso.componentLineFamilyEquiv_decoder ⟨none, line⟩
  rw [row.wholeMarkedIso.componentLineFamilyEquiv_none line] at decoder
  have sourceLabel := definition514ComponentLineEmbedding_label
    (ambientOrbit realization permutation).molecule
    (ambientOrbit realization permutation).previousLabels none line
  have targetLabel := definition514ComponentLineEmbedding_label
    row.actualMarked.molecule row.actualMarked.previousLabels none
    (row.wholeMarkedIso.canonicalResidualRestrictionIso.dataIso.incidenceIso.lineEquiv line)
  exact targetLabel.symm.trans
    ((congrArg row.actualMarked.molecule.1.labels decoder).trans
      ((row.wholeIso.label_map _).trans sourceLabel))

private def retainedOrbitMarkedIso : Definition514AnyRootMarkedExactFIso
    ⟨(ordered realization).retainedRepresentative.rootLabels, componentOrbit realization permutation⟩
    (canonicalRetainedAnyRootMarkedExactF (ambientOrbit realization permutation)) where
  moleculeIso := section5Equation561RetainedOrbitIso (ordered realization) permutation
  previous_mem_map line := by
    let reconstructed := reconstruction realization
    let componentPermutation := (definition514Equation561ConstructedAmbientAllocatedPermutationEquiv
      reconstructed permutation).2 none
    let ambientIso := definition514MarkedRelabelByNonrootPermutationIso reconstructed.ambient permutation
    have original := reconstructed.retainedIso.symm.previous_mem_map line
    have moved := (canonicalRetainedAnyRootMarkedExactFIso ambientIso).previous_mem_map
      (reconstructed.retainedIso.symm.moleculeIso.dataIso.incidenceIso.lineEquiv line)
    exact moved.trans (original.trans
      (definition514MarkedRelabelByNonrootPermutation_previous_mem_iff
        (ordered realization).retainedRepresentative.marked componentPermutation line).symm)

/-- The actual residual recovers exactly the encoded retained component,
including its original marking and literal root set. -/
def componentIso : Definition514AnyRootMarkedExactFIso
    ⟨(ordered realization).retainedRepresentative.rootLabels, componentOrbit realization permutation⟩
    (canonicalRetainedAnyRootMarkedExactF row.actualMarked) :=
  (retainedOrbitMarkedIso (realization := realization) (permutation := permutation)).trans
    (canonicalRetainedAnyRootMarkedExactFIso row.wholeMarkedIso)

/-- Complete line order is the concrete allocation order already proved for
this permutation; no arbitrary nonroot-permutation covariance is inferred. -/
theorem component_order
    (first second : (componentOrbit realization permutation).molecule.1.data.incidence.Line) :
    (canonicalRetainedAnyRootMarkedExactF row.actualMarked).marked.molecule.1.labels
        (row.componentIso.moleculeIso.dataIso.incidenceIso.lineEquiv first) <
      (canonicalRetainedAnyRootMarkedExactF row.actualMarked).marked.molecule.1.labels
        (row.componentIso.moleculeIso.dataIso.incidenceIso.lineEquiv second) ↔
      (componentOrbit realization permutation).molecule.1.labels first <
        (componentOrbit realization permutation).molecule.1.labels second := by
  have reader (line : (componentOrbit realization permutation).molecule.1.data.incidence.Line) :
      (canonicalRetainedAnyRootMarkedExactF row.actualMarked).marked.molecule.1.labels
          (row.componentIso.moleculeIso.dataIso.incidenceIso.lineEquiv line) =
        (ambientOrbit realization permutation).molecule.1.labels
          (definition514Equation561AssembledComponentLineEmbedding (ordered realization) none line) := by
    have composed := marked_trans_line
      (retainedOrbitMarkedIso (realization := realization) (permutation := permutation))
      (canonicalRetainedAnyRootMarkedExactFIso row.wholeMarkedIso) line
    exact (congrArg
      (canonicalRetainedAnyRootMarkedExactF row.actualMarked).marked.molecule.1.labels composed).trans
      ((row.residual_label _).trans
        (section5Equation561RetainedOrbitIso_label (ordered realization) permutation line))
  exact (iff_of_eq (congrArg₂ (fun a b : ℕ => a < b) (reader first) (reader second))).trans
    (section5Equation561ActualRetainedRelabeledEmbedding_lt_iff choice realization permutation first second)

private def actualMarkedAtComponentRoots : Definition514MarkedExactFAtRoot parameters ell
    (ordered realization).retainedRepresentative.rootLabels where
  molecule := ⟨(canonicalRetainedAnyRootMarkedExactF row.actualMarked).marked.molecule.1, by
    have regular := (canonicalRetainedAnyRootMarkedExactF row.actualMarked).marked.molecule.2
    exact (congrArg (fun roots => Definition57ExactIsFRepresentativeAtRoot parameters ell roots
      (canonicalRetainedAnyRootMarkedExactF row.actualMarked).marked.molecule.1)
      row.componentIso.rootLabels_eq).mpr regular⟩
  previousLabels := (canonicalRetainedAnyRootMarkedExactF row.actualMarked).marked.previousLabels
  previousLabels_subset := (canonicalRetainedAnyRootMarkedExactF row.actualMarked).marked.previousLabels_subset

private def componentOrderIso : Definition514MarkedOrderPreservingIso
    (componentOrbit realization permutation) row.actualMarkedAtComponentRoots where
  markedIso := {
    moleculeIso := row.componentIso.moleculeIso
    previous_mem_map := row.componentIso.previous_mem_map }
  order_within_component first second _ less := (row.component_order second first).mpr less

/-- The actual row's retained equation-(5.42) input is read through the
encoded component map. This consumes the genuine previous-label transport,
with a coherent cumulant, rather than assuming an input identity. -/
theorem component_input_readback
    (d : ℕ) (fA : PhasePoint d → ℝ) (cumulant : Definition514RelabelingCoherentCumulant d)
    (initial : Configuration d
      (canonicalRetainedAnyRootMarkedExactF row.actualMarked).marked.molecule.1.data.incidence.lineCount) :
    definition514MarkedEquation542Input d
        (canonicalRetainedAnyRootMarkedExactF row.actualMarked).marked fA
        (cumulant.value (canonicalRetainedAnyRootMarkedExactF row.actualMarked).marked.previousLabels) initial =
      definition514MarkedEquation542Input d (componentOrbit realization permutation) fA
        (cumulant.value (componentOrbit realization permutation).previousLabels)
        (row.componentIso.moleculeIso.dataIso.configurationEquiv d initial) := by
  have natural := row.componentOrderIso.markedEquation542Input_natural d fA
    (cumulant.value (componentOrbit realization permutation).previousLabels) initial
  rw [← cumulant.value_eq_pullback row.componentOrderIso] at natural
  exact natural

variable (presentation : ActualMarkedScalarPresentation (componentOrbit realization permutation) two)

private def nativeIso : MoleculeDataIso presentation.markedNone.molecule.1.data
    row.markedNone.molecule.1.data :=
  presentation.noneIso.dataIso.symm.trans row.componentIso.moleculeIso.dataIso

private theorem nativeIso_line
    (line : (componentOrbit realization permutation).molecule.1.data.incidence.Line) :
    (row.nativeIso presentation).incidenceIso.lineEquiv
        (presentation.noneIso.dataIso.incidenceIso.lineEquiv line) =
      row.componentIso.moleculeIso.dataIso.incidenceIso.lineEquiv line := by
  change row.componentIso.moleculeIso.dataIso.incidenceIso.lineEquiv
    (presentation.noneIso.dataIso.incidenceIso.lineEquiv.symm
      (presentation.noneIso.dataIso.incidenceIso.lineEquiv line)) = _
  rw [Equiv.symm_apply_apply]

private theorem nativeIso_order
    (first second : presentation.markedNone.molecule.1.data.incidence.Line) :
    row.markedNone.molecule.1.labels
        ((row.nativeIso presentation).incidenceIso.lineEquiv first) <
      row.markedNone.molecule.1.labels
        ((row.nativeIso presentation).incidenceIso.lineEquiv second) ↔
      presentation.markedNone.molecule.1.labels first <
        presentation.markedNone.molecule.1.labels second := by
  exact composed_order
    (first := (componentOrbit realization permutation).molecule.1)
    (second := presentation.markedNone.molecule.1) (third := row.markedNone.molecule.1)
    presentation.noneIso.dataIso row.componentIso.moleculeIso.dataIso
    presentation.order row.component_order first second

private theorem nativeIso_configuration {d : ℕ}
    (initial : Configuration d row.markedNone.molecule.1.data.incidence.lineCount) :
    presentation.noneIso.dataIso.configurationEquiv d
        ((row.nativeIso presentation).configurationEquiv d initial) =
      row.componentIso.moleculeIso.dataIso.configurationEquiv d initial := by
  exact composed_configuration presentation.noneIso.dataIso row.componentIso.moleculeIso.dataIso initial

private theorem nativeIso_root {d : ℕ}
    (root : MoleculeRootConfiguration d row.markedNone.molecule.1.data) :
    (row.nativeIso presentation).rootConfigurationMeasurableEquiv d root =
      (presentation.noneIso.dataIso.rootConfigurationMeasurableEquiv d).symm
        (row.componentIso.moleculeIso.dataIso.rootConfigurationMeasurableEquiv d root) := by
  apply (presentation.noneIso.dataIso.rootConfigurationMeasurableEquiv d).injective
  have cancel := (presentation.noneIso.dataIso.rootConfigurationMeasurableEquiv d).apply_symm_apply
    (row.componentIso.moleculeIso.dataIso.rootConfigurationMeasurableEquiv d root)
  erw [cancel]
  funext original
  simp only [MoleculeDataIso.rootConfigurationMeasurableEquiv_apply]
  apply congrArg root
  apply Subtype.ext
  exact row.nativeIso_line presentation original.1

private theorem native_input
    (d : ℕ) (fA : PhasePoint d → ℝ) (cumulant : Definition514RelabelingCoherentCumulant d) :
    (fun initial => definition514MarkedEquation542Input d presentation.markedNone fA
      (presentation.pullbackCumulant d
        (cumulant.value (componentOrbit realization permutation).previousLabels))
      ((row.nativeIso presentation).configurationEquiv d initial)) =
      definition514MarkedEquation542Input d row.markedNone fA
        (cumulant.value row.markedNone.previousLabels) := by
  funext initial
  calc
    definition514MarkedEquation542Input d presentation.markedNone fA
        (presentation.pullbackCumulant d
          (cumulant.value (componentOrbit realization permutation).previousLabels))
        ((row.nativeIso presentation).configurationEquiv d initial) =
        definition514MarkedEquation542Input d (componentOrbit realization permutation) fA
          (cumulant.value (componentOrbit realization permutation).previousLabels)
          (presentation.noneIso.dataIso.configurationEquiv d
            ((row.nativeIso presentation).configurationEquiv d initial)) :=
      presentation.input_readback d fA _ _
    _ = definition514MarkedEquation542Input d (componentOrbit realization permutation) fA
        (cumulant.value (componentOrbit realization permutation).previousLabels)
        (row.componentIso.moleculeIso.dataIso.configurationEquiv d initial) :=
      congrArg _ (row.nativeIso_configuration presentation initial)
    _ = definition514MarkedEquation542Input d row.markedNone fA
        (cumulant.value row.markedNone.previousLabels) initial :=
      (row.component_input_readback d fA cumulant initial).symm

private def retainedRootIntegral
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (fA : PhasePoint d → ℝ) (cumulant : Definition514RelabelingCoherentCumulant d) :
    MoleculeRootConfiguration d row.markedNone.molecule.1.data → ℝ :=
  nativeRootRow row.markedNone.molecule.1.data epsilon
    (markedActualNativeLocalOperator (actualRealizedPairSplit two row.pair) row.small
      (ambientOrbit realization permutation).previousLabels
      (actualRealizedPairSplit_hasPaperRoots two row.pair) hd positive tau none
      (definition514MarkedEquation542Input d row.markedNone fA
        (cumulant.value row.markedNone.previousLabels)))

private theorem ae_native_functions_readback
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (fA : PhasePoint d → ℝ) (cumulant : Definition514RelabelingCoherentCumulant d) :
    ∀ᵐ root : MoleculeRootConfiguration d row.markedNone.molecule.1.data ∂volume,
      presentedRootIntegral presentation hd positive tau fA
          (cumulant.value (componentOrbit realization permutation).previousLabels)
          ((row.nativeIso presentation).rootConfigurationMeasurableEquiv d root) =
        row.retainedRootIntegral hd positive tau fA cumulant root := by
  exact ae_presentedRootIntegral_to_none presentation
    (actualRealizedPairSplit two row.pair) row.small
    (ambientOrbit realization permutation).previousLabels
    (actualRealizedPairSplit_hasPaperRoots two row.pair)
    (row.nativeIso presentation) (row.nativeIso_order presentation) hd positive tau fA
    (cumulant.value (componentOrbit realization permutation).previousLabels)
    (definition514MarkedEquation542Input d row.markedNone fA
      (cumulant.value row.markedNone.previousLabels))
    (row.native_input presentation d fA cumulant)

/-- The actual ambient row's retained native integral is the independent
retained component at the exact encoded permutation. The source and target
are both actual splits, with complete signed weights and original epsilon
factors. This is a fixed-input root-AE identity; the existing actual native
contraction supplies integrability when the recurrence is formed. -/
theorem ae_component_integral_readback
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (fA : PhasePoint d → ℝ) (cumulant : Definition514RelabelingCoherentCumulant d) :
    ∀ᵐ root : MoleculeRootConfiguration d row.markedNone.molecule.1.data ∂volume,
      row.retainedRootIntegral hd positive tau fA cumulant root =
        presentedRootIntegral presentation hd positive tau fA
          (cumulant.value (componentOrbit realization permutation).previousLabels)
          ((presentation.noneIso.dataIso.rootConfigurationMeasurableEquiv d).symm
            (row.componentIso.moleculeIso.dataIso.rootConfigurationMeasurableEquiv d root)) := by
  exact ae_flip_readback
    (presentedRootIntegral presentation hd positive tau fA
      (cumulant.value (componentOrbit realization permutation).previousLabels))
    (row.retainedRootIntegral hd positive tau fA cumulant)
    ((row.nativeIso presentation).rootConfigurationMeasurableEquiv d)
    (fun root => (presentation.noneIso.dataIso.rootConfigurationMeasurableEquiv d).symm
      (row.componentIso.moleculeIso.dataIso.rootConfigurationMeasurableEquiv d root))
    (row.nativeIso_root presentation) (row.ae_native_functions_readback presentation hd positive tau fA cumulant)

private theorem component_roots (d : ℕ)
    (z : Definition514RootLabelConfiguration d realization.retainedRepresentative.rootLabels) :
    row.componentIso.moleculeIso.dataIso.rootConfigurationMeasurableEquiv d
        (definition514RootConfigurationOfLabels d row.actualMarkedAtComponentRoots z) =
      definition514RootConfigurationOfLabels d (componentOrbit realization permutation) z :=
  row.componentOrderIso.rootConfigurationOfLabels_natural d z

end ActualRetainedAllocatedOrbitRow

private theorem retained_supported
    (full : (reconstruction realization).ambient.molecule.1.data.IsFull)
    (noLinks : (reconstruction realization).ambient.molecule.1.data.incidence.linkCount = 0) :
    realization.retainedRepresentative.marked.molecule.1.data.IsFull ∧
      realization.retainedRepresentative.marked.molecule.1.data.incidence.linkCount = 0 := by
  let reconstructed := reconstruction realization
  have componentFull := definition514ComponentPart_isFull reconstructed.ambient.molecule
    reconstructed.ambient.previousLabels full none
  have componentNoLinks := (definition514ActualComponentRestriction reconstructed.ambient.molecule
    reconstructed.ambient.previousLabels none).target_linkCount_eq_zero_of_source noLinks
  have data : (ordered realization).retainedRepresentative.marked.molecule.1.data =
      realization.retainedRepresentative.marked.molecule.1.data :=
    definition514Equation561OrderPreservingIndependentRHSRealization_component_data realization none
  have links : realization.retainedRepresentative.marked.molecule.1.data.incidence.linkCount =
      (canonicalRetainedAnyRootMarkedExactF reconstructed.ambient).marked.molecule.1.data.incidence.linkCount := by
    exact (congrArg (fun molecule : MoleculeData => molecule.incidence.linkCount) data).symm.trans
      (by simpa using (Fintype.card_congr
        reconstructed.retainedIso.moleculeIso.dataIso.incidenceIso.linkEquiv).symm)
  have orderedFull := reconstructed.retainedIso.moleculeIso.dataIso.isFull_iff.mpr componentFull
  exact ⟨(congrArg (fun molecule : MoleculeData => molecule.IsFull) data).mp orderedFull,
    links.trans componentNoLinks⟩

private theorem rootLabels_preserving
    {H : Finset ℕ} (marked : Definition514MarkedExactFAtRoot parameters ell H) (d : ℕ) :
    MeasurePreserving (definition514RootConfigurationOfLabels d marked) := by
  let names : RootLine marked.molecule.1.data.layers ≃ {label : ℕ // label ∈ H} :=
    (LineLabeling.rootLineEquivRootLabelSet marked.molecule.1).trans
      (Equiv.subtypeEquivRight (fun label => by
        rw [definition57ExactFAtRoot_rootLabelSet_eq marked.molecule]))
  let chart := MeasurableEquiv.piCongrLeft
    (fun _ : RootLine marked.molecule.1.data.layers => PhasePoint d) names.symm
  have preserving : MeasurePreserving chart := volume_measurePreserving_piCongrLeft _ names.symm
  convert preserving using 1
  funext z root
  change z _ = (Equiv.piCongrLeft
    (fun _ : RootLine marked.molecule.1.data.layers => PhasePoint d) names.symm) z root
  simp only [Equiv.piCongrLeft_apply_eq_cast, cast_eq, Equiv.symm_symm]
  apply congrArg z
  apply Subtype.ext
  rfl

private def retainedClassAtOriginalRoots :
    {class_ : Definition514AnyRootMarkedExactFClass parameters ell //
      definition514AnyRootMarkedExactFClassRootLabels parameters ell class_ =
          realization.retainedRepresentative.rootLabels ∧
        Definition514Equation561RetainedClassEligible parameters ell class_} :=
  ⟨choice.retainedClass, by
    exact (congrArg (definition514AnyRootMarkedExactFClassRootLabels parameters ell)
      realization.retainedClass_eq).symm, choice.retainedClass_eligible⟩

private def presentedRetainedTerm
    {Q : Finset ℕ} {marked : Definition514MarkedExactFAtRoot parameters ell Q}
    {two : 2 ≤ parameters.Lambda}
    (presentation : ActualMarkedScalarPresentation marked two)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (fA : PhasePoint d → ℝ) (previous : Definition514MarkedLabelConfiguration d marked → ℝ)
    (z : Definition514RootLabelConfiguration d Q) : ℝ :=
  presentedRootIntegral presentation hd positive tau fA previous
    ((presentation.noneIso.dataIso.rootConfigurationMeasurableEquiv d).symm
      (definition514RootConfigurationOfLabels d marked z))

private def independentRetainedTerm
    (two : 2 ≤ parameters.Lambda)
    (supported : realization.retainedRepresentative.marked.molecule.1.data.IsFull ∧
      realization.retainedRepresentative.marked.molecule.1.data.incidence.linkCount = 0)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (fA : PhasePoint d → ℝ) (cumulant : Definition514RelabelingCoherentCumulant d)
    (sigma : Definition514Equation561RealizedComponentPermutation (ordered realization) none)
    (z : Definition514RootLabelConfiguration d realization.retainedRepresentative.rootLabels) : ℝ :=
  let presentation := actualMarkedRepresentativeOrbitPresentation
    realization.retainedRepresentative.marked realization.retainedQualified two supported sigma
  let component := definition514MarkedRelabelByNonrootPermutation
    (ordered realization).retainedRepresentative.marked sigma
  presentedRetainedTerm presentation hd positive tau fA (cumulant.value component.previousLabels) z

variable {realization permutation}

private def actualRetainedTerm
    {two : 2 ≤ parameters.Lambda}
    (row : ActualRetainedAllocatedOrbitRow realization permutation two)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (fA : PhasePoint d → ℝ) (cumulant : Definition514RelabelingCoherentCumulant d)
    (z : Definition514RootLabelConfiguration d realization.retainedRepresentative.rootLabels) : ℝ :=
  row.retainedRootIntegral hd positive tau fA cumulant
    (definition514RootConfigurationOfLabels d row.actualMarkedAtComponentRoots z)

private theorem ae_actualRetainedTerm_presented
    {two : 2 ≤ parameters.Lambda}
    (row : ActualRetainedAllocatedOrbitRow realization permutation two)
    (presentation : ActualMarkedScalarPresentation (componentOrbit realization permutation) two)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (fA : PhasePoint d → ℝ) (cumulant : Definition514RelabelingCoherentCumulant d) :
    ∀ᵐ z : Definition514RootLabelConfiguration d realization.retainedRepresentative.rootLabels ∂volume,
      actualRetainedTerm row hd positive tau fA cumulant z =
        presentedRetainedTerm presentation hd positive tau fA
          (cumulant.value (componentOrbit realization permutation).previousLabels) z := by
  exact ae_pullback_readback
    (definition514RootConfigurationOfLabels d row.actualMarkedAtComponentRoots)
    (rootLabels_preserving row.actualMarkedAtComponentRoots d)
    (presentedRootIntegral presentation hd positive tau fA
      (cumulant.value (componentOrbit realization permutation).previousLabels))
    (row.retainedRootIntegral hd positive tau fA cumulant)
    (definition514RootConfigurationOfLabels d (componentOrbit realization permutation))
    (row.componentIso.moleculeIso.dataIso.rootConfigurationMeasurableEquiv d)
    (presentation.noneIso.dataIso.rootConfigurationMeasurableEquiv d).symm
    (row.component_roots d)
    (row.ae_component_integral_readback presentation hd positive tau fA cumulant)

private theorem ae_actualRetainedTerm_eq
    {two : 2 ≤ parameters.Lambda}
    (row : ActualRetainedAllocatedOrbitRow realization permutation two)
    (supported : realization.retainedRepresentative.marked.molecule.1.data.IsFull ∧
      realization.retainedRepresentative.marked.molecule.1.data.incidence.linkCount = 0)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (fA : PhasePoint d → ℝ) (cumulant : Definition514RelabelingCoherentCumulant d) :
    ∀ᵐ z : Definition514RootLabelConfiguration d realization.retainedRepresentative.rootLabels ∂volume,
      actualRetainedTerm row hd positive tau fA cumulant z =
        independentRetainedTerm realization two supported hd positive tau fA cumulant
          ((definition514Equation561ConstructedAmbientAllocatedPermutationEquiv
            (reconstruction realization) permutation).2 none) z := by
  exact ae_actualRetainedTerm_presented row
    (actualMarkedRepresentativeOrbitPresentation realization.retainedRepresentative.marked
      realization.retainedQualified two supported
      ((definition514Equation561ConstructedAmbientAllocatedPermutationEquiv
        (reconstruction realization) permutation).2 none))
    hd positive tau fA cumulant

variable (realization)

/-- The original ambient nonroot orbit with its actual retained integrals.
The other component terms remain independent nonconstant functions for the
single-root consumer. Unsupported whole rows retain their original zero
branch; every supported term is a genuine full physical split. -/
def actualRetainedAllocatedOrbitAverage
    (two : 2 ≤ parameters.Lambda)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (fA : PhasePoint d → ℝ) (cumulant : Definition514RelabelingCoherentCumulant d)
    (singleTerm : (root : Definition514Equation561DiscardedRoot choice) →
      Definition514Equation561RealizedComponentPermutation (ordered realization) (some root) → ℝ)
    (z : Definition514RootLabelConfiguration d realization.retainedRepresentative.rootLabels) : ℝ :=
  if supported : (reconstruction realization).ambient.molecule.1.data.IsFull ∧
      (reconstruction realization).ambient.molecule.1.data.incidence.linkCount = 0 then
    (∑ permutation : NonrootLinePermutation (reconstruction realization).ambient.molecule.1,
      actualRetainedTerm (actualRetainedAllocatedOrbitRow realization permutation two
        supported.1 supported.2) hd positive tau fA cumulant z *
        ∏ root, singleTerm root ((definition514Equation561ConstructedAmbientAllocatedPermutationEquiv
          (reconstruction realization) permutation).2 (some root))) /
      ((reconstruction realization).ambient.molecule.1.data.layers.nonrootLineNumber.factorial : ℝ)
  else 0

/-- The genuine retained row now consumes the existing nonconstant allocation
sum. All ambient permutations and factorials are retained. The result uses
the original eligible AnyRoot class at its literal original root labels;
the unsupported whole branch stays zero. This supplies the retained factor
of (5.61), leaving the separately proved single factor to be substituted. -/
theorem ae_actualRetainedAllocatedOrbitAverage_eq_class
    (two : 2 ≤ parameters.Lambda)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (fA : PhasePoint d → ℝ) (cumulant : Definition514RelabelingCoherentCumulant d)
    (singleTerm : (root : Definition514Equation561DiscardedRoot choice) →
      Definition514Equation561RealizedComponentPermutation (ordered realization) (some root) → ℝ) :
    ∀ᵐ z : Definition514RootLabelConfiguration d realization.retainedRepresentative.rootLabels ∂volume,
      actualRetainedAllocatedOrbitAverage realization two hd positive tau fA cumulant singleTerm z =
        if (reconstruction realization).ambient.molecule.1.data.IsFull ∧
            (reconstruction realization).ambient.molecule.1.data.incidence.linkCount = 0 then
          actualEligibleMarkedClassOrbitScalar (retainedClassAtOriginalRoots realization)
            two hd positive tau fA cumulant z *
            ∏ root : Definition514Equation561DiscardedRoot choice,
              (∑ sigma, singleTerm root sigma) /
                ((definition514Equation561RealizedMarkedComponent (ordered realization) (some root)
                  ).molecule.1.data.layers.nonrootLineNumber.factorial : ℝ)
        else 0 := by
  by_cases supported : (reconstruction realization).ambient.molecule.1.data.IsFull ∧
      (reconstruction realization).ambient.molecule.1.data.incidence.linkCount = 0
  · let retainedSupport := retained_supported realization supported.1 supported.2
    have terms := ae_all_iff.mpr (fun permutation :
        NonrootLinePermutation (reconstruction realization).ambient.molecule.1 =>
      ae_actualRetainedTerm_eq (actualRetainedAllocatedOrbitRow realization permutation two
        supported.1 supported.2) retainedSupport hd positive tau fA cumulant)
    have classReadback := ae_actualEligibleMarkedClassOrbitScalar_readback
      (retainedClassAtOriginalRoots realization) realization.retainedRepresentative.marked
      realization.retainedClass_eq realization.retainedQualified two hd positive tau fA cumulant
    filter_upwards [terms, classReadback] with z termEqual classEqual
    unfold actualRetainedAllocatedOrbitAverage
    rw [dite_eq_left supported, ite_eq_left supported, classEqual]
    let term : (part : Definition514Equation561Component choice) →
        Definition514Equation561RealizedComponentPermutation (ordered realization) part → ℝ :=
      fun part => match part with
        | none => fun sigma => independentRetainedTerm realization two retainedSupport
            hd positive tau fA cumulant sigma z
        | some root => singleTerm root
    have reindex := section5Equation561ActualNonconstantOrbitAverage (ordered realization) term
    have numerator :
        (∑ permutation : NonrootLinePermutation (reconstruction realization).ambient.molecule.1,
          actualRetainedTerm (actualRetainedAllocatedOrbitRow realization permutation two
            supported.1 supported.2) hd positive tau fA cumulant z *
            ∏ root, singleTerm root ((definition514Equation561ConstructedAmbientAllocatedPermutationEquiv
              (reconstruction realization) permutation).2 (some root))) =
        ∑ permutation : NonrootLinePermutation (reconstruction realization).ambient.molecule.1,
          ∏ part, term part ((definition514Equation561ConstructedAmbientAllocatedPermutationEquiv
            (reconstruction realization) permutation).2 part) := by
      apply Finset.sum_congr rfl
      intro permutation _
      rw [termEqual permutation, Fintype.prod_option]; rfl
    rw [numerator]
    erw [reindex, Fintype.prod_option]
    have retainedAverage :
        (∑ sigma, term none sigma) /
            ((definition514Equation561RealizedMarkedComponent (ordered realization) none
              ).molecule.1.data.layers.nonrootLineNumber.factorial : ℝ) =
          actualMarkedRepresentativeOrbitScalar realization.retainedRepresentative.marked
            realization.retainedQualified two hd positive tau fA cumulant z := by
      unfold actualMarkedRepresentativeOrbitScalar
      rw [dite_eq_left retainedSupport]
      rfl
    exact congrArg₂ (fun a b : ℝ => a * b) retainedAverage rfl
  · exact Filter.Eventually.of_forall (fun _ => by
      rw [actualRetainedAllocatedOrbitAverage, dite_eq_right supported, ite_eq_right supported])

end

end Boltzmann.HardSphere.Section5ActualAE.Topological

namespace Boltzmann.HardSphere.Section5ActualAE.Topological

open Classical MeasureTheory Boltzmann.Molecule
open scoped BigOperators

noncomputable section

variable {parameters : Definition57Parameters} {ell s : ℕ}
  {choice : Definition514Equation561IndependentClassChoice parameters ell (Finset.Icc 1 s)}
  (realization : Definition514Equation561IndependentRHSRealization
    (definition514Equation561IndependentRHSOfClassChoice choice))

/-- The retained root conull set is chosen before ALL single-component
functions. This is the actual quantifier order needed to substitute their
phase-dependent values at the other original roots. The finite retained
row and original class exceptional sets are independent of those values. -/
theorem ae_actualRetainedAllocatedOrbitAverage_eq_class_allSingleTerms
    (two : 2 ≤ parameters.Lambda)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (fA : PhasePoint d → ℝ) (cumulant : Definition514RelabelingCoherentCumulant d)
    :
    ∀ᵐ z : Definition514RootLabelConfiguration d realization.retainedRepresentative.rootLabels ∂volume,
      ∀ singleTerm : (root : Definition514Equation561DiscardedRoot choice) →
          Definition514Equation561RealizedComponentPermutation (ordered realization) (some root) → ℝ,
      actualRetainedAllocatedOrbitAverage realization two hd positive tau fA cumulant singleTerm z =
        if (reconstruction realization).ambient.molecule.1.data.IsFull ∧
            (reconstruction realization).ambient.molecule.1.data.incidence.linkCount = 0 then
          actualEligibleMarkedClassOrbitScalar (retainedClassAtOriginalRoots realization)
            two hd positive tau fA cumulant z *
            ∏ root : Definition514Equation561DiscardedRoot choice,
              (∑ sigma, singleTerm root sigma) /
                ((definition514Equation561RealizedMarkedComponent (ordered realization) (some root)
                  ).molecule.1.data.layers.nonrootLineNumber.factorial : ℝ)
        else 0 := by
  by_cases supported : (reconstruction realization).ambient.molecule.1.data.IsFull ∧
      (reconstruction realization).ambient.molecule.1.data.incidence.linkCount = 0
  · let retainedSupport := retained_supported realization supported.1 supported.2
    have terms := ae_all_iff.mpr (fun permutation :
        NonrootLinePermutation (reconstruction realization).ambient.molecule.1 =>
      ae_actualRetainedTerm_eq (actualRetainedAllocatedOrbitRow realization permutation two
        supported.1 supported.2) retainedSupport hd positive tau fA cumulant)
    have classReadback := ae_actualEligibleMarkedClassOrbitScalar_readback
      (retainedClassAtOriginalRoots realization) realization.retainedRepresentative.marked
      realization.retainedClass_eq realization.retainedQualified two hd positive tau fA cumulant
    filter_upwards [terms, classReadback] with z termEqual classEqual
    intro singleTerm
    unfold actualRetainedAllocatedOrbitAverage
    rw [dite_eq_left supported, ite_eq_left supported, classEqual]
    let term : (part : Definition514Equation561Component choice) →
        Definition514Equation561RealizedComponentPermutation (ordered realization) part → ℝ :=
      fun part => match part with
        | none => fun sigma => independentRetainedTerm realization two retainedSupport
            hd positive tau fA cumulant sigma z
        | some root => singleTerm root
    have reindex := section5Equation561ActualNonconstantOrbitAverage (ordered realization) term
    have numerator :
        (∑ permutation : NonrootLinePermutation (reconstruction realization).ambient.molecule.1,
          actualRetainedTerm (actualRetainedAllocatedOrbitRow realization permutation two
            supported.1 supported.2) hd positive tau fA cumulant z *
            ∏ root, singleTerm root ((definition514Equation561ConstructedAmbientAllocatedPermutationEquiv
              (reconstruction realization) permutation).2 (some root))) =
        ∑ permutation : NonrootLinePermutation (reconstruction realization).ambient.molecule.1,
          ∏ part, term part ((definition514Equation561ConstructedAmbientAllocatedPermutationEquiv
            (reconstruction realization) permutation).2 part) := by
      apply Finset.sum_congr rfl
      intro permutation _
      rw [termEqual permutation, Fintype.prod_option]; rfl
    rw [numerator]
    erw [reindex, Fintype.prod_option]
    have retainedAverage :
        (∑ sigma, term none sigma) /
            ((definition514Equation561RealizedMarkedComponent (ordered realization) none
              ).molecule.1.data.layers.nonrootLineNumber.factorial : ℝ) =
          actualMarkedRepresentativeOrbitScalar realization.retainedRepresentative.marked
            realization.retainedQualified two hd positive tau fA cumulant z := by
      unfold actualMarkedRepresentativeOrbitScalar
      rw [dite_eq_left retainedSupport]
      rfl
    exact congrArg₂ (fun a b : ℝ => a * b) retainedAverage rfl
  · exact Filter.Eventually.of_forall (fun _ _ => by
      rw [actualRetainedAllocatedOrbitAverage, dite_eq_right supported, ite_eq_right supported])


end

end Boltzmann.HardSphere.Section5ActualAE.Topological
