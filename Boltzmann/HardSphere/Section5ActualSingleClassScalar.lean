module

public import Boltzmann.HardSphere.Section5ActualMarkedClassScalar
public import Boltzmann.HardSphere.Definition514RootPhaseProjection
public import Boltzmann.HardSphere.Definition514SingleClassMarkedEmbedding

/-!
# Actual single-component scalar at its original root phase

A discarded component has empty previous marking and the original
Definition-5.11 T class. To present its full signed native operator by an
actual split, temporarily mark every line and use the existing retained
scalar presentation. Only the presentation's data map and order are used:
the input remains the tensor product, not the full-marked cumulant input.

The comparison is on phase volume at the component's unique root. This
uses the proved singleton root chart, not evaluation of a general root-AE
identity on a prescribed slice. No equation-(5.15) certificate, L1 premise,
or constancy of a nonroot permutation orbit is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5ActualAE.Topological

open Classical MeasureTheory Boltzmann.Molecule
open scoped BigOperators

noncomputable section

private def allMarked
    {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    (M : Definition57ExactFAtRoot parameters ell Q) :
    Definition514MarkedExactFAtRoot parameters ell Q where
  molecule := M
  previousLabels := M.1.labels.labelSet
  previousLabels_subset := Finset.Subset.refl _

private theorem allMarked_qualified
    {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    (M : Definition57ExactFAtRoot parameters ell Q) :
    Definition514RootDescendsIntoLabels M.1 (allMarked M).previousLabels := by
  refine ⟨Finset.Subset.refl _, ?_⟩
  intro root _
  apply Or.inr
  refine ⟨root, ?_, Or.inl rfl⟩
  apply (M.1.labels.mem_linesLabeledBy M.1.labels.labelSet root).mpr
  exact (M.1.labels.mem_labelSet _).mpr ⟨root, rfl⟩

private theorem tensor_input_natural
    {d : ℕ} {first second : MoleculeData} (iso : MoleculeDataIso first second)
    (fA : PhasePoint d → ℝ) (initial : Configuration d second.incidence.lineCount) :
    (∏ line : first.incidence.Line, fA ((iso.configurationEquiv d initial) line.val)) =
      ∏ line : second.incidence.Line, fA (initial line.val) := by
  apply Fintype.prod_equiv iso.incidenceIso.lineEquiv
  intro line
  apply congrArg fA
  change initial (iso.incidenceIso.lineEquiv (Identity.equivFin.symm line.val)).val =
    initial (iso.incidenceIso.lineEquiv line).val
  exact congrArg (fun sourceLine => initial (iso.incidenceIso.lineEquiv sourceLine).val)
    (Identity.equivFin.symm_apply_apply line)

private theorem constant_root_preserving
    {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    (M : Definition57ExactFAtRoot parameters ell Q) (Hprev : Finset ℕ)
    (root : Definition514SingleRoot M Hprev) (d : ℕ) :
    MeasurePreserving
      (fun phase : PhasePoint d =>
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
    exact (definition514SingleRootPhaseMeasurableEquiv_apply M Hprev d root
      (fun _ => phase)).symm
  rw [constant] at preserving
  exact preserving

private theorem ae_constant_root_transport
    {d : ℕ} {first second : MoleculeData} (iso : MoleculeDataIso first second)
    (firstRow : MoleculeRootConfiguration d first → ℝ)
    (secondRow : MoleculeRootConfiguration d second → ℝ)
    (preserving : MeasurePreserving
      (fun phase : PhasePoint d => (fun _ : RootLine first.layers => phase)))
    (natural : ∀ᵐ point : MoleculeRootConfiguration d second ∂volume,
      firstRow (iso.rootConfigurationMeasurableEquiv d point) = secondRow point) :
    ∀ᵐ phase : PhasePoint d ∂volume,
      firstRow (fun _ => phase) = secondRow (fun _ => phase) := by
  let rootMap : MoleculeRootConfiguration d second ≃ᵐ MoleculeRootConfiguration d first :=
    iso.rootConfigurationMeasurableEquiv d
  have originalRoots :=
    ((iso.measurePreserving_rootConfigurationMeasurableEquiv d).symm rootMap).quasiMeasurePreserving.ae natural
  have phases := preserving.quasiMeasurePreserving.ae originalRoots
  filter_upwards [phases] with phase equal
  have inverseConstant : rootMap.symm (fun _ => phase) = fun _ => phase := by
    apply rootMap.injective
    rw [rootMap.apply_symm_apply]
    funext line
    exact (iso.rootConfigurationMeasurableEquiv_apply d (fun _ => phase) line).symm
  change firstRow (rootMap (rootMap.symm (fun _ => phase))) =
    secondRow (rootMap.symm (fun _ => phase)) at equal
  rw [rootMap.apply_symm_apply, inverseConstant] at equal
  exact equal

private def presentedTensorScalar
    {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    {marked : Definition514MarkedExactFAtRoot parameters ell Q}
    {two : 2 ≤ parameters.Lambda}
    (presentation : ActualMarkedScalarPresentation marked two)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (fA : PhasePoint d → ℝ) (phase : PhasePoint d) : ℝ :=
  let targetSplit := actualRealizedPairSplit two presentation.pair
  let targetRoots := actualRealizedPairSplit_hasPaperRoots two presentation.pair
  let targetH := marked.previousLabels.image
    (section5ActualOrderedRootNormalizationPermutation marked.molecule.1)
  associatedIntegralEpsilonFactor d presentation.markedNone.molecule.1.data epsilon *
    ∫ nonroot : MoleculeNonrootConfiguration d presentation.markedNone.molecule.1.data,
      markedActualNativeLocalOperator targetSplit presentation.small targetH targetRoots hd positive tau none
        (fun initial => ∏ line : presentation.markedNone.molecule.1.data.incidence.Line,
          fA (initial line.val))
        (assembleMoleculeConfiguration
          (MoleculeDataIso.canonicalNormalizedLineLabeling presentation.markedNone.molecule.1.data)
          ((fun _ => phase), nonroot))

variable {parameters : Definition57Parameters} {ell N s : ℕ} {fits : s ≤ N}
  (split : Definition510Equation525526PhysicalSplitBoundary N ell s parameters fits)
  (small : (definition510RootedTruncatedPenroseData (retainedBaseOriginal split) fits).AllRootComponentsSmall
    parameters.Lambda split.source.2.1.1)
  (Hprev : Finset ℕ)
  (roots : Definition510Equation525PhysicalSourceHasPaperRoots split.source)
  (root : Definition514SingleRoot ((canonicalSourceSplit split).retainedOwnerMolecule small) Hprev)

private abbrev owner := (canonicalSourceSplit split).retainedOwnerMolecule small

private abbrev single :=
  definition514SingleComponentExactFAtRoot (owner split small) Hprev root

private abbrev marked := allMarked (single split small Hprev root)

include roots in
private theorem single_root_before
    (first second : (single split small Hprev root).1.data.incidence.Line)
    (firstRoot : (single split small Hprev root).1.data.layers.IsRootLine first)
    (secondNonroot : ¬ (single split small Hprev root).1.data.layers.IsRootLine second) :
    (single split small Hprev root).1.labels first < (single split small Hprev root).1.labels second := by
  have member := (markedActualComponent_isRootLine_iff_label_mem split small Hprev (some root) first).mp firstRoot
  have absent : (single split small Hprev root).1.labels second ∉ Finset.Icc 1 s :=
    mt (markedActualComponent_isRootLine_iff_label_mem split small Hprev (some root) second).mpr secondNonroot
  have lower := (Finset.mem_Icc.mp (markedActualComponentBounds split small Hprev roots (some root) second)).1
  have upper := (Finset.mem_Icc.mp member).2
  have beyond : s < (single split small Hprev root).1.labels second := by
    apply lt_of_not_ge
    intro bounded
    exact absent (Finset.mem_Icc.mpr ⟨lower, bounded⟩)
  exact lt_of_le_of_lt upper beyond

/-- The actual `none` proxy for one genuine discarded component. The full
marking supplies only this presentation; the original single class and its
empty marking are unchanged. -/
def actualSingleScalarPresentation
    (two : 2 ≤ parameters.Lambda)
    (full : (single split small Hprev root).1.data.IsFull)
    (noLinks : (single split small Hprev root).1.data.incidence.linkCount = 0) :
    ActualMarkedScalarPresentation (marked split small Hprev root) two :=
  actualMarkedScalarPresentation (marked split small Hprev root) two
    (single_root_before split small Hprev roots root)
    (allMarked_qualified (single split small Hprev root)) full noLinks

/-- One actual proxy tensor row. This is a row to be summed over the
original nonroot permutations, not an already averaged class weight. -/
def actualSingleTensorProxyScalar
    (two : 2 ≤ parameters.Lambda)
    (full : (single split small Hprev root).1.data.IsFull)
    (noLinks : (single split small Hprev root).1.data.incidence.linkCount = 0)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (fA : PhasePoint d → ℝ) (phase : PhasePoint d) : ℝ :=
  presentedTensorScalar
    (actualSingleScalarPresentation split small Hprev roots root two full noLinks)
    hd positive tau fA phase

private theorem ae_single_tensor_presented
    {two : 2 ≤ parameters.Lambda}
    (presentation : ActualMarkedScalarPresentation (marked split small Hprev root) two)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (fA : PhasePoint d → ℝ) :
    ∀ᵐ phase : PhasePoint d ∂volume,
      associatedIntegralEpsilonFactor d (single split small Hprev root).1.data epsilon *
          (∫ nonroot : MoleculeNonrootConfiguration d (single split small Hprev root).1.data,
            markedActualNativeLocalOperator split small Hprev roots hd positive tau (some root)
              (fun initial => ∏ line : (single split small Hprev root).1.data.incidence.Line,
                fA (initial line.val))
              (assembleMoleculeConfiguration
                (MoleculeDataIso.canonicalNormalizedLineLabeling (single split small Hprev root).1.data)
                ((fun _ => phase), nonroot))) =
        presentedTensorScalar presentation hd positive tau fA phase := by
  let targetSplit := actualRealizedPairSplit two presentation.pair
  let targetRoots := actualRealizedPairSplit_hasPaperRoots two presentation.pair
  let targetH := (single split small Hprev root).1.labels.labelSet.image
    (section5ActualOrderedRootNormalizationPermutation (single split small Hprev root).1)
  let iso : MoleculeDataIso (single split small Hprev root).1.data
      presentation.markedNone.molecule.1.data := presentation.noneIso.dataIso
  let density := fun initial : Configuration d (single split small Hprev root).1.data.incidence.lineCount =>
    ∏ line : (single split small Hprev root).1.data.incidence.Line, fA (initial line.val)
  let targetDensity := fun initial : Configuration d presentation.markedNone.molecule.1.data.incidence.lineCount =>
    ∏ line : presentation.markedNone.molecule.1.data.incidence.Line, fA (initial line.val)
  let firstRow : MoleculeRootConfiguration d (single split small Hprev root).1.data → ℝ := fun point =>
    associatedIntegralEpsilonFactor d (single split small Hprev root).1.data epsilon *
      ∫ nonroot : MoleculeNonrootConfiguration d (single split small Hprev root).1.data,
        markedActualNativeLocalOperator split small Hprev roots hd positive tau (some root) density
          (assembleMoleculeConfiguration
            (MoleculeDataIso.canonicalNormalizedLineLabeling (single split small Hprev root).1.data)
            (point, nonroot))
  let secondRow : MoleculeRootConfiguration d presentation.markedNone.molecule.1.data → ℝ := fun point =>
    associatedIntegralEpsilonFactor d presentation.markedNone.molecule.1.data epsilon *
      ∫ nonroot : MoleculeNonrootConfiguration d presentation.markedNone.molecule.1.data,
        markedActualNativeLocalOperator targetSplit presentation.small targetH targetRoots hd positive tau none targetDensity
          (assembleMoleculeConfiguration
            (MoleculeDataIso.canonicalNormalizedLineLabeling presentation.markedNone.molecule.1.data)
            (point, nonroot))
  have natural : ∀ᵐ point : MoleculeRootConfiguration d presentation.markedNone.molecule.1.data ∂volume,
      firstRow (iso.rootConfigurationMeasurableEquiv d point) = secondRow point := by
    have law := ae_markedActualRootIntegral_ordered (first := split) (second := targetSplit)
      small presentation.small Hprev targetH roots targetRoots (some root) none iso
      presentation.order hd positive tau density
    have input : (fun initial => density (iso.configurationEquiv d initial)) = targetDensity := by
      funext initial
      exact tensor_input_natural iso fA initial
    erw [input] at law
    exact law
  exact ae_constant_root_transport iso firstRow secondRow
    (constant_root_preserving (owner split small) Hprev root d) natural

/-- The complete actual single tensor row equals its ordered proxy row at
almost every original root phase. Both associated-integral epsilon factors
and both full native signed operators remain literal. -/
theorem ae_actualSingleTensorScalar_sorted_readback
    (two : 2 ≤ parameters.Lambda)
    (full : (single split small Hprev root).1.data.IsFull)
    (noLinks : (single split small Hprev root).1.data.incidence.linkCount = 0)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (fA : PhasePoint d → ℝ) :
    ∀ᵐ phase : PhasePoint d ∂volume,
      associatedIntegralEpsilonFactor d (single split small Hprev root).1.data epsilon *
          (∫ nonroot : MoleculeNonrootConfiguration d (single split small Hprev root).1.data,
            markedActualNativeLocalOperator split small Hprev roots hd positive tau (some root)
              (fun initial => ∏ line : (single split small Hprev root).1.data.incidence.Line,
                fA (initial line.val))
              (assembleMoleculeConfiguration
                (MoleculeDataIso.canonicalNormalizedLineLabeling (single split small Hprev root).1.data)
                ((fun _ => phase), nonroot))) =
        actualSingleTensorProxyScalar split small Hprev roots root two full noLinks hd positive tau fA phase := by
  exact ae_single_tensor_presented split small Hprev roots root
    (actualSingleScalarPresentation split small Hprev roots root two full noLinks) hd positive tau fA

/-- The actual empty-marked input in (5.60) gives the same single row.
The temporary full marking of the proxy does not enter the original input
or its canonical empty-marked T class. -/
theorem ae_actualSingleComponentScalar_sorted_readback
    (previousSubset : Hprev ⊆ (owner split small).1.labels.labelSet)
    (two : 2 ≤ parameters.Lambda)
    (full : (single split small Hprev root).1.data.IsFull)
    (noLinks : (single split small Hprev root).1.data.incidence.linkCount = 0)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (fA : PhasePoint d → ℝ) (cumulant : Definition514NormalizedRelabelingCoherentCumulant d) :
    ∀ᵐ phase : PhasePoint d ∂volume,
      associatedIntegralEpsilonFactor d (single split small Hprev root).1.data epsilon *
          (∫ nonroot : MoleculeNonrootConfiguration d (single split small Hprev root).1.data,
            markedActualNativeLocalOperator split small Hprev roots hd positive tau (some root)
              (definition514CanonicalMarkedComponentEquation542Input d
                (markedActualInputMolecule split small Hprev previousSubset) fA cumulant (some root))
              (assembleMoleculeConfiguration
                (MoleculeDataIso.canonicalNormalizedLineLabeling (single split small Hprev root).1.data)
                ((fun _ => phase), nonroot))) =
        actualSingleTensorProxyScalar split small Hprev roots root two full noLinks hd positive tau fA phase := by
  have input : definition514CanonicalMarkedComponentEquation542Input d
      (markedActualInputMolecule split small Hprev previousSubset) fA cumulant (some root) =
      fun initial => ∏ line : (single split small Hprev root).1.data.incidence.Line, fA (initial line.val) := by
    funext initial
    exact definition514CanonicalMarkedComponentEquation542Input_some_eq_tensor d
      (markedActualInputMolecule split small Hprev previousSubset) fA cumulant root initial
  rw [input]
  exact ae_actualSingleTensorScalar_sorted_readback split small Hprev roots root two full noLinks hd positive tau fA

end

end Boltzmann.HardSphere.Section5ActualAE.Topological
