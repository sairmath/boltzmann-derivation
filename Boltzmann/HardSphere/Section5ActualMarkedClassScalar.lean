module

public import Boltzmann.HardSphere.Section5ActualOrderedRootNormalization
public import Boltzmann.HardSphere.Section5FullRegularRetainedCoverage
public import Boltzmann.HardSphere.Section5ActualPairRegimeIdentification
public import Boltzmann.HardSphere.Section5MarkedActualRootIntegralOrdered
public import Boltzmann.HardSphere.Section5MarkedActualInputProduct
public import Boltzmann.HardSphere.Definition514RetainedClassEligibility
public import Boltzmann.Molecule.CanonicalComponentRestrictionAllRecovery

/-!
# Actual split presentation of a retained marked scalar

An eligible marked representative keeps its original previous-label marking.
Root descent rules out every discarded single component, so its canonical
residual is the restriction to all components. Increasing normalization and
the existing full regular coverage then realize this same molecule as the
actual `none` part of a genuine split. The constructed data map preserves
all label comparisons and the marked input.

The final consumer transports the complete signed root integral of an actual
retained component to this presentation on the ORIGINAL component's root
measure. This is the presentation/readback step for the nonconstant class
scalar; no orbit has been collapsed and no class descent is asserted here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5ActualAE.Topological

open Classical MeasureTheory Boltzmann.Molecule
open Boltzmann.Molecule.ComponentRestrictionConstruction
open scoped BigOperators

noncomputable section

variable {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}

private theorem qualified_residual_eq_univ
    (marked : Definition514MarkedExactFAtRoot parameters ell Q)
    (qualified : Definition514RootDescendsIntoLabels
      marked.molecule.1 marked.previousLabels) :
    definition514CanonicalResidualComponents marked.molecule.1 marked.previousLabels = Finset.univ := by
  let M := marked.molecule
  have ownerOfShare (first second : M.1.data.incidence.Line)
      (share : Definition514LinesShareComponent M.1.data first second) :
      definition57ExactComponentOfLine M.1 first = definition57ExactComponentOfLine M.1 second := by
    apply (definition57320_componentOfLine_eq_iff_eq_or_linesConnectedVia
      M.2.1.2.1 first second).mpr
    simpa only [Definition514LinesShareComponent,
      definition57320_atomsAt_top_eq_atomFinset M.2.1.2.1] using share
  apply Finset.eq_univ_iff_forall.mpr
  intro component
  obtain ⟨root, isRoot, owner⟩ := M.2.1.2.2.2.1 component
  by_contra absent
  obtain ⟨unmarked, _unique, _uniqueRoot, onlyRoot⟩ :=
    (definition514CanonicalResidual_discarded_iff_single M marked.previousLabels component).mp absent
  rcases qualified.2 root ((M.1.data.layers.mem_rootLines root).mpr isRoot) with another | previous
  · obtain ⟨other, otherRoot, different, connected⟩ := another
    have otherOwner := (ownerOfShare root other (Or.inr connected)).symm.trans owner
    have otherEq := onlyRoot other
      ⟨(M.1.data.layers.mem_rootLines other).mp otherRoot, otherOwner⟩
    have rootEq := onlyRoot root ⟨isRoot, owner⟩
    exact different (otherEq.trans rootEq.symm)
  · obtain ⟨line, member, share⟩ := previous
    exact unmarked line ((ownerOfShare root line share).symm.trans owner)
      ((M.1.labels.mem_linesLabeledBy marked.previousLabels line).mp member)

private abbrev sortedM (marked : Definition514MarkedExactFAtRoot parameters ell Q) :=
  section5ActualOrderedRootNormalizedMolecule marked.molecule.1

private abbrev sortedPrevious (marked : Definition514MarkedExactFAtRoot parameters ell Q) :=
  marked.previousLabels.image (section5ActualOrderedRootNormalizationPermutation marked.molecule.1)

private theorem root_fits (marked : Definition514MarkedExactFAtRoot parameters ell Q) :
    marked.molecule.1.data.layers.rootLineNumber ≤ marked.molecule.1.data.incidence.particleLineNumber := by
  have partition := marked.molecule.1.data.layers.rootLineNumber_add_nonrootLineNumber
  omega

private def sortedMarked
    (marked : Definition514MarkedExactFAtRoot parameters ell Q)
    (rootBefore : ∀ root nonroot : marked.molecule.1.data.incidence.Line,
      marked.molecule.1.data.layers.IsRootLine root →
        ¬ marked.molecule.1.data.layers.IsRootLine nonroot →
          marked.molecule.1.labels root < marked.molecule.1.labels nonroot) :
    Definition514MarkedExactFAtRoot parameters ell
      (Finset.Icc 1 marked.molecule.1.data.layers.rootLineNumber) := by
  have regular := marked.molecule.2.postcomposeLabels
    (section5ActualOrderedRootNormalizationPermutation marked.molecule.1)
  have rootImage : Q.image (section5ActualOrderedRootNormalizationPermutation marked.molecule.1) =
      Finset.Icc 1 marked.molecule.1.data.layers.rootLineNumber := by
    calc
      Q.image (section5ActualOrderedRootNormalizationPermutation marked.molecule.1) =
          (marked.molecule.1.labels.rootLabelSet marked.molecule.1.data.layers).image
            (section5ActualOrderedRootNormalizationPermutation marked.molecule.1) :=
        congrArg (fun labels : Finset ℕ => labels.image
          (section5ActualOrderedRootNormalizationPermutation marked.molecule.1))
          (definition57ExactFAtRoot_rootLabelSet_eq marked.molecule).symm
      _ = (sortedM marked).labels.rootLabelSet (sortedM marked).data.layers :=
        (LabeledMolecule.postcomposeLabels_rootLabelSet marked.molecule.1
          (section5ActualOrderedRootNormalizationPermutation marked.molecule.1)).symm
      _ = _ := section5ActualOrderedRootNormalizedMolecule_rootLabelSet marked.molecule.1 rootBefore
  rw [rootImage] at regular
  refine ⟨⟨sortedM marked, regular⟩, sortedPrevious marked, ?_⟩
  change marked.previousLabels.image _ ⊆ (marked.molecule.1.postcomposeLabels _).labels.labelSet
  rw [LabeledMolecule.postcomposeLabels_labelSet]
  exact Finset.image_subset_image marked.previousLabels_subset

private def wholePhysicalIso
    {N s : ℕ} {fits : s ≤ N}
    (split : Definition510Equation525526PhysicalSplitBoundary N ell s parameters fits)
    (small : (definition510RootedTruncatedPenroseData (retainedBaseOriginal split) fits).AllRootComponentsSmall
      parameters.Lambda split.source.2.1.1)
    (roots : Definition510Equation525PhysicalSourceHasPaperRoots split.source) :
    PhysicalLabeledMoleculeIso (retainedCanonicalOneLayer split).molecule
      ((canonicalSourceSplit split).retainedOwnerMolecule small).1 :=
  (canonicalSourceSplit split).realization.retainedPhysicalIsoRetainedWithExternalRoots
    (definition510Equation526PhysicalSplit_retainedRerootStable_of_paperRoots _ roots)

/-- Genuine actual split data for one supported retained scalar. The marking
is the image of the ORIGINAL previous labels under increasing normalization. -/
structure ActualMarkedScalarPresentation
    (marked : Definition514MarkedExactFAtRoot parameters ell Q)
    (two : 2 ≤ parameters.Lambda) where
  pair : ActualFullRealizedPair
    (N := marked.molecule.1.data.incidence.particleLineNumber)
    (ell := ell) (s_le_N := root_fits marked) two
  small : actualRealizedPairIsRegular two pair
  previousSubset : sortedPrevious marked ⊆
    ((canonicalSourceSplit (actualRealizedPairSplit two pair)).retainedOwnerMolecule small).1.labels.labelSet
  noneIso : PhysicalLabeledMoleculeIso (sortedM marked)
    (definition514ActualComponentOneLayerMolecule
      ((canonicalSourceSplit (actualRealizedPairSplit two pair)).retainedOwnerMolecule small)
      (sortedPrevious marked) none).molecule

/-- Full regular coverage constructs the actual `none` presentation. In
particular its existence does not assume that the proposed proxy is already
one of the actual component parts. -/
def actualMarkedScalarPresentation
    (marked : Definition514MarkedExactFAtRoot parameters ell Q)
    (two : 2 ≤ parameters.Lambda)
    (rootBefore : ∀ root nonroot : marked.molecule.1.data.incidence.Line,
      marked.molecule.1.data.layers.IsRootLine root →
        ¬ marked.molecule.1.data.layers.IsRootLine nonroot →
          marked.molecule.1.labels root < marked.molecule.1.labels nonroot)
    (qualified : Definition514RootDescendsIntoLabels marked.molecule.1 marked.previousLabels)
    (full : marked.molecule.1.data.IsFull)
    (noLinks : marked.molecule.1.data.incidence.linkCount = 0) :
    ActualMarkedScalarPresentation marked two := by
  let normalized := sortedMarked marked rootBefore
  let left := definition514MarkedOneLayerMolecule normalized
  have regular : Definition57ExactIsFRepresentative parameters ell
      marked.molecule.1.data.layers.rootLineNumber left.molecule :=
    (definition57ExactIsFRepresentativeAtRoot_Icc_iff _ _ _ _).mp normalized.molecule.2
  have bounded : left.molecule.labels.labelSet ⊆
      Finset.Icc 1 marked.molecule.1.data.incidence.particleLineNumber := by
    change (section5ActualOrderedRootNormalizedMolecule marked.molecule.1).labels.labelSet ⊆ _
    rw [section5ActualOrderedRootNormalizedMolecule_labelSet]
  have realization := exists_actualPair_of_full_regular
    (s_le_N := root_fits marked) two left regular full noLinks bounded
  let pair := Classical.choose realization
  let originalIso := Classical.choice (Classical.choose_spec realization)
  let split := actualRealizedPairSplit two pair
  have small : actualRealizedPairIsRegular two pair := by
    apply (sourceRootComponentsSmall_iff_retainedRegular split).mpr
    exact ((originalIso.trans (actualRealizedPairRetainedPhysicalIso two pair)).physicalExactIsFRepresentative_iff
      parameters ell marked.molecule.1.data.layers.rootLineNumber).mpr ⟨regular, noLinks⟩
  let roots := actualRealizedPairSplit_hasPaperRoots two pair
  let physical : PhysicalLabeledMoleculeIso (sortedM marked)
      ((canonicalSourceSplit split).retainedOwnerMolecule small).1 :=
    originalIso.trans (wholePhysicalIso split small roots)
  have previousSubset : sortedPrevious marked ⊆
      ((canonicalSourceSplit split).retainedOwnerMolecule small).1.labels.labelSet := by
    rw [physical.labelSet_eq]
    exact normalized.previousLabels_subset
  let target := markedActualInputMolecule split small (sortedPrevious marked) previousSubset
  let markedIso : Definition514MarkedExactFAtRootIso normalized target :=
    { moleculeIso := physical.toLabeledMoleculeIso
      previous_mem_map := fun line => by
        change ((canonicalSourceSplit split).retainedOwnerMolecule small).1.labels
            (physical.dataIso.incidenceIso.lineEquiv line) ∈ sortedPrevious marked ↔
          (sortedM marked).labels line ∈ sortedPrevious marked
        exact Iff.of_eq (congrArg (fun label => label ∈ sortedPrevious marked)
          (physical.label_map line)) }
  have normalizedQualified : Definition514RootDescendsIntoLabels
      normalized.molecule.1 normalized.previousLabels :=
    (definition514RootDescendsIntoLabels_postcomposeLabels_image_iff marked.molecule.1
      marked.previousLabels (section5ActualOrderedRootNormalizationPermutation marked.molecule.1)).mpr qualified
  have selected : definition514CanonicalResidualComponents target.molecule.1 target.previousLabels =
      Finset.univ := by
    rw [← markedIso.canonicalResidualComponents_map,
      qualified_residual_eq_univ normalized normalizedQualified]
    exact Finset.map_univ_equiv markedIso.componentEquiv
  have restrictionIso : PhysicalLabeledMoleculeIso target.molecule.1
      (definition514ActualComponentOneLayerMolecule target.molecule target.previousLabels none).molecule := by
    change PhysicalLabeledMoleculeIso target.molecule.1
      (canonicalComponentRestrictionLabeledMolecule target.molecule.1
        (definition514CanonicalResidualComponents target.molecule.1 target.previousLabels))
    rw [selected]
    exact target.molecule.1.canonicalComponentRestrictionAllPhysicalIso
  exact ⟨pair, small, previousSubset, physical.trans restrictionIso⟩

namespace ActualMarkedScalarPresentation

variable {marked : Definition514MarkedExactFAtRoot parameters ell Q} {two : 2 ≤ parameters.Lambda}
  (presentation : ActualMarkedScalarPresentation marked two)

/-- The actual marked residual of the constructed split, with the transported
original previous-label set and its original exact-F certificate. -/
def markedNone :=
  definition514CanonicalRetainedMarkedExactFAtRoot
    (markedActualInputMolecule (actualRealizedPairSplit two presentation.pair)
      presentation.small (sortedPrevious marked) presentation.previousSubset)

/-- The previous labels of this actual presentation are the image under its
one explicit increasing normalization permutation. -/
def previousLabelEquiv :
    {label : ℕ // label ∈ marked.previousLabels} ≃
      {label : ℕ // label ∈ presentation.markedNone.previousLabels} :=
  definition514FinsetImageEquiv marked.previousLabels
    (section5ActualOrderedRootNormalizationPermutation marked.molecule.1)

/-- Pull the original joint previous-label function to this presentation's
literal marked-label carrier. -/
def pullbackCumulant (d : ℕ)
    (previous : Definition514MarkedLabelConfiguration d marked → ℝ) :
    Definition514MarkedLabelConfiguration d presentation.markedNone → ℝ :=
  fun target => previous (fun label => target (presentation.previousLabelEquiv label))

private theorem previous_mem_map (line : marked.molecule.1.data.incidence.Line) :
    presentation.markedNone.molecule.1.labels
        (presentation.noneIso.dataIso.incidenceIso.lineEquiv line) ∈
      presentation.markedNone.previousLabels ↔
        marked.molecule.1.labels line ∈ marked.previousLabels := by
  erw [presentation.noneIso.label_map]
  change section5ActualOrderedRootNormalizationPermutation marked.molecule.1
      (marked.molecule.1.labels line) ∈ marked.previousLabels.image
        (section5ActualOrderedRootNormalizationPermutation marked.molecule.1) ↔ _
  constructor
  · intro member
    obtain ⟨label, member, same⟩ := Finset.mem_image.mp member
    have label_eq := (section5ActualOrderedRootNormalizationPermutation marked.molecule.1).injective same
    simpa only [label_eq] using member
  · intro member
    exact Finset.mem_image.mpr ⟨marked.molecule.1.labels line, member, rfl⟩

private theorem previous_line_readback
    (label : {label : ℕ // label ∈ marked.previousLabels}) :
    definition514MarkedLineOfPreviousLabel presentation.markedNone
        (presentation.previousLabelEquiv label) =
      presentation.noneIso.dataIso.incidenceIso.lineEquiv
        (definition514MarkedLineOfPreviousLabel marked label) := by
  apply presentation.markedNone.molecule.1.labels.injective
  rw [definition514MarkedLineOfPreviousLabel_label]
  erw [presentation.noneIso.label_map]
  change section5ActualOrderedRootNormalizationPermutation marked.molecule.1 label.1 =
    section5ActualOrderedRootNormalizationPermutation marked.molecule.1
      (marked.molecule.1.labels (definition514MarkedLineOfPreviousLabel marked label))
  rw [definition514MarkedLineOfPreviousLabel_label]

private theorem previous_configuration_readback (d : ℕ)
    (initial : Configuration d presentation.markedNone.molecule.1.data.incidence.lineCount) :
    (fun label => definition514MarkedLabelConfigurationOfFull d presentation.markedNone initial
      (presentation.previousLabelEquiv label)) =
      definition514MarkedLabelConfigurationOfFull d marked
        (presentation.noneIso.dataIso.configurationEquiv d initial) := by
  funext label
  simp only [definition514MarkedLabelConfigurationOfFull,
    presentation.previous_line_readback,
    MoleculeDataIso.configurationEquiv_apply, MoleculeDataIso.lineFinEquiv_apply]
  rfl

/-- The constructed actual part satisfies the full line order required by
the already proved signed native covariance. -/
theorem order (first second : marked.molecule.1.data.incidence.Line) :
    presentation.markedNone.molecule.1.labels
        (presentation.noneIso.dataIso.incidenceIso.lineEquiv first) <
      presentation.markedNone.molecule.1.labels
        (presentation.noneIso.dataIso.incidenceIso.lineEquiv second) ↔
      marked.molecule.1.labels first < marked.molecule.1.labels second := by
  erw [presentation.noneIso.label_map, presentation.noneIso.label_map]
  exact section5ActualOrderedRootNormalizedMolecule_lt_iff marked.molecule.1 first second

/-- The proxy reads an original root by its rank in the ORIGINAL literal
root set. Thus the root reader does not depend on the nonroot labeling. -/
theorem root_label
    (rootBefore : ∀ root nonroot : marked.molecule.1.data.incidence.Line,
      marked.molecule.1.data.layers.IsRootLine root →
        ¬ marked.molecule.1.data.layers.IsRootLine nonroot →
          marked.molecule.1.labels root < marked.molecule.1.labels nonroot)
    (root : marked.molecule.1.data.incidence.Line)
    (isRoot : marked.molecule.1.data.layers.IsRootLine root) :
    presentation.markedNone.molecule.1.labels
        (presentation.noneIso.dataIso.incidenceIso.lineEquiv root) =
      (Q.filter (fun earlier => earlier < marked.molecule.1.labels root)).card + 1 := by
  erw [presentation.noneIso.label_map]
  change section5ActualOrderedRootNormalizationPermutation marked.molecule.1
    (marked.molecule.1.labels root) = _
  rw [section5ActualOrderedRootNormalizationPermutation_root_apply
    marked.molecule.1 rootBefore root isRoot,
    definition57ExactFAtRoot_rootLabelSet_eq marked.molecule]

/-- The original marked input is transported exactly, with no product or
symmetry premise imposed on its joint previous-label function. -/
theorem input_readback (d : ℕ) (fA : PhasePoint d → ℝ)
    (previous : Definition514MarkedLabelConfiguration d marked → ℝ)
    (initial : Configuration d presentation.markedNone.molecule.1.data.incidence.lineCount) :
    definition514MarkedEquation542Input d presentation.markedNone fA
        (presentation.pullbackCumulant d previous) initial =
      definition514MarkedEquation542Input d marked fA previous
        (presentation.noneIso.dataIso.configurationEquiv d initial) := by
  let lineEquiv := presentation.noneIso.dataIso.incidenceIso.lineEquiv
  have product :
      (∏ line : marked.molecule.1.data.incidence.Line,
        if marked.molecule.1.labels line ∈ marked.previousLabels then 1
        else fA ((presentation.noneIso.dataIso.configurationEquiv d initial) line.val)) =
      ∏ line : presentation.markedNone.molecule.1.data.incidence.Line,
        if presentation.markedNone.molecule.1.labels line ∈ presentation.markedNone.previousLabels then 1
        else fA (initial line.val) := by
    apply Fintype.prod_equiv lineEquiv
    intro line
    change (if marked.molecule.1.labels line ∈ marked.previousLabels then 1
        else fA ((presentation.noneIso.dataIso.configurationEquiv d initial) line.val)) =
      (if presentation.markedNone.molecule.1.labels (lineEquiv line) ∈
          presentation.markedNone.previousLabels then 1
        else fA (initial (lineEquiv line).val))
    have membership := presentation.previous_mem_map line
    by_cases member : marked.molecule.1.labels line ∈ marked.previousLabels
    · have targetMember : presentation.markedNone.molecule.1.labels (lineEquiv line) ∈
          presentation.markedNone.previousLabels := membership.mpr member
      exact (ite_eq_left member).trans (ite_eq_left targetMember).symm
    · have targetAbsent : presentation.markedNone.molecule.1.labels (lineEquiv line) ∉
          presentation.markedNone.previousLabels := fun targetMember => member (membership.mp targetMember)
      have pointReader : (presentation.noneIso.dataIso.configurationEquiv d initial) line.val =
          initial (lineEquiv line).val := by
        change initial (lineEquiv (Identity.equivFin.symm line.val)).val =
          initial (lineEquiv line).val
        exact congrArg (fun sourceLine => initial (lineEquiv sourceLine).val)
          (Identity.equivFin.symm_apply_apply line)
      exact (ite_eq_right member).trans ((congrArg fA pointReader).trans (ite_eq_right targetAbsent).symm)
  unfold definition514MarkedEquation542Input
  rw [← product]
  unfold pullbackCumulant
  rw [presentation.previous_configuration_readback d initial]

end ActualMarkedScalarPresentation

section OriginalActualComponent

variable {N s : ℕ} {fits : s ≤ N}
  (split : Definition510Equation525526PhysicalSplitBoundary N ell s parameters fits)
  (small : (definition510RootedTruncatedPenroseData (retainedBaseOriginal split) fits).AllRootComponentsSmall
    parameters.Lambda split.source.2.1.1)
  (Hprev : Finset ℕ)
  (roots : Definition510Equation525PhysicalSourceHasPaperRoots split.source)
  (previousSubset : Hprev ⊆ ((canonicalSourceSplit split).retainedOwnerMolecule small).1.labels.labelSet)

private abbrev sourceMarked := definition514CanonicalRetainedMarkedExactFAtRoot
  (markedActualInputMolecule split small Hprev previousSubset)

include roots in
private theorem actual_root_before
    (root nonroot : (sourceMarked split small Hprev previousSubset).molecule.1.data.incidence.Line)
    (isRoot : (sourceMarked split small Hprev previousSubset).molecule.1.data.layers.IsRootLine root)
    (isNonroot : ¬ (sourceMarked split small Hprev previousSubset).molecule.1.data.layers.IsRootLine nonroot) :
    (sourceMarked split small Hprev previousSubset).molecule.1.labels root <
      (sourceMarked split small Hprev previousSubset).molecule.1.labels nonroot := by
  have rootMember := (markedActualComponent_isRootLine_iff_label_mem split small Hprev none root).mp isRoot
  have notRootMember : (sourceMarked split small Hprev previousSubset).molecule.1.labels nonroot ∉
      Finset.Icc 1 s := mt
        (markedActualComponent_isRootLine_iff_label_mem split small Hprev none nonroot).mpr isNonroot
  have positiveLabel : 1 ≤ (sourceMarked split small Hprev previousSubset).molecule.1.labels nonroot :=
    (Finset.mem_Icc.mp (markedActualComponentBounds split small Hprev roots none nonroot)).1
  have upper : (sourceMarked split small Hprev previousSubset).molecule.1.labels root ≤ s :=
    (Finset.mem_Icc.mp rootMember).2
  have beyond : s < (sourceMarked split small Hprev previousSubset).molecule.1.labels nonroot := by
    apply lt_of_not_ge
    intro bounded
    exact notRootMember (Finset.mem_Icc.mpr ⟨positiveLabel, bounded⟩)
  exact lt_of_le_of_lt upper beyond

private def sourcePresentation
    (two : 2 ≤ parameters.Lambda)
    (full : (sourceMarked split small Hprev previousSubset).molecule.1.data.IsFull)
    (noLinks : (sourceMarked split small Hprev previousSubset).molecule.1.data.incidence.linkCount = 0) :=
  actualMarkedScalarPresentation (sourceMarked split small Hprev previousSubset) two
    (actual_root_before split small Hprev roots previousSubset)
    (definition514CanonicalRetainedMarkedExactFAtRoot_qualified
      (markedActualInputMolecule split small Hprev previousSubset)).rootDescent full noLinks

private theorem root_labels_preserving
    {Q : Finset ℕ} (marked : Definition514MarkedExactFAtRoot parameters ell Q) (d : ℕ) :
    MeasurePreserving (definition514RootConfigurationOfLabels d marked) := by
  let names : RootLine marked.molecule.1.data.layers ≃ {label : ℕ // label ∈ Q} :=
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

/-- For a full supported actual retained component, the constructed proxy's
actual `none` scalar equals the ORIGINAL signed scalar at almost every
original literal root configuration. The joint previous-label function is
only pulled through its explicit induced equivalence. No operator identity,
representative compatibility, or all-root pointwise certificate is an input. -/
theorem ae_actualMarkedRetainedScalar_sorted_readback
    (two : 2 ≤ parameters.Lambda)
    (full : (sourceMarked split small Hprev previousSubset).molecule.1.data.IsFull)
    (noLinks : (sourceMarked split small Hprev previousSubset).molecule.1.data.incidence.linkCount = 0)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (fA : PhasePoint d → ℝ)
    (previous : Definition514MarkedLabelConfiguration d (sourceMarked split small Hprev previousSubset) → ℝ) :
    let marked := sourceMarked split small Hprev previousSubset
    let presentation := sourcePresentation split small Hprev roots previousSubset two full noLinks
    let targetSplit := actualRealizedPairSplit two presentation.pair
    let targetRoots := actualRealizedPairSplit_hasPaperRoots two presentation.pair
    let iso := presentation.noneIso.dataIso
    ∀ᵐ z : Definition514RootLabelConfiguration d
        (definition514CanonicalRetainedRootLabels (markedActualInputMolecule split small Hprev previousSubset)) ∂volume,
      associatedIntegralEpsilonFactor d marked.molecule.1.data epsilon *
          (∫ nonroot : MoleculeNonrootConfiguration d marked.molecule.1.data,
            markedActualNativeLocalOperator split small Hprev roots hd positive tau none
              (definition514MarkedEquation542Input d marked fA previous)
              (assembleMoleculeConfiguration (MoleculeDataIso.canonicalNormalizedLineLabeling marked.molecule.1.data)
                (definition514RootConfigurationOfLabels d marked z, nonroot))) =
        associatedIntegralEpsilonFactor d presentation.markedNone.molecule.1.data epsilon *
          ∫ nonroot : MoleculeNonrootConfiguration d presentation.markedNone.molecule.1.data,
            markedActualNativeLocalOperator targetSplit presentation.small (sortedPrevious marked)
              targetRoots hd positive tau none
              (definition514MarkedEquation542Input d presentation.markedNone fA
                (presentation.pullbackCumulant d previous))
              (assembleMoleculeConfiguration
                (MoleculeDataIso.canonicalNormalizedLineLabeling presentation.markedNone.molecule.1.data)
                ((iso.rootConfigurationMeasurableEquiv d).symm
                  (definition514RootConfigurationOfLabels d marked z), nonroot)) := by
  let marked := sourceMarked split small Hprev previousSubset
  let presentation := sourcePresentation split small Hprev roots previousSubset two full noLinks
  let targetSplit := actualRealizedPairSplit two presentation.pair
  let targetRoots := actualRealizedPairSplit_hasPaperRoots two presentation.pair
  let iso := presentation.noneIso.dataIso
  have natural := ae_markedActualRootIntegral_ordered
    (first := split) (second := targetSplit)
    small presentation.small Hprev (sortedPrevious marked) roots targetRoots none none
    iso presentation.order hd positive tau
    (definition514MarkedEquation542Input d marked fA previous)
  have input : (fun initial => definition514MarkedEquation542Input d marked fA previous
        (iso.configurationEquiv d initial)) =
      definition514MarkedEquation542Input d presentation.markedNone fA
        (presentation.pullbackCumulant d previous) := by
    funext initial
    exact (presentation.input_readback d fA previous initial).symm
  erw [input] at natural
  let rootMap := iso.rootConfigurationMeasurableEquiv d
  have originalRoots := ((iso.measurePreserving_rootConfigurationMeasurableEquiv d).symm rootMap).quasiMeasurePreserving.ae natural
  have originalLabels := (root_labels_preserving marked d).quasiMeasurePreserving.ae originalRoots
  filter_upwards [originalLabels] with z equal
  have cancel : iso.rootConfigurationMeasurableEquiv d
      (rootMap.symm (definition514RootConfigurationOfLabels d marked z)) =
      definition514RootConfigurationOfLabels d marked z :=
    rootMap.apply_symm_apply (definition514RootConfigurationOfLabels d marked z)
  erw [cancel] at equal
  exact equal

end OriginalActualComponent

end

end Boltzmann.HardSphere.Section5ActualAE.Topological
