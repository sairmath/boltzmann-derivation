module

public import Boltzmann.HardSphere.Section5ActualMarkedClassScalar
public import Boltzmann.HardSphere.Definition514MarkedComponentInverseAssembly

/-!
# Actual retained marked class scalars on the original literal roots

The scalar below retains the original AnyRoot marked class and its literal
root set. It chooses a qualified representative, uses the existing
Q-normalization, and sums every original nonroot permutation with the
original factorial denominator. Each term is a complete actual signed
native integral on a genuine sorted `none` presentation.

The representative law is an equality almost everywhere on the original
literal root measure. It uses the actual ordered root-integral theorem and
the existing finite normalized-orbit equivalence, with no pointwise
equation-(5.15) family or assumption of orbit constancy. Nonfull and linked
representatives contribute zero. Integrability remains the responsibility
of the existing actual input and native contraction producers.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5ActualAE.Topological

open Classical MeasureTheory Boltzmann.Molecule
open Definition514MarkedExactFAtRootIso
open scoped BigOperators

noncomputable section

variable {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}

private abbrev normalized (marked : Definition514MarkedExactFAtRoot parameters ell Q) :=
  definition514QNormalizedMarkedExactFAtRoot marked

private abbrev orbitMarked (marked : Definition514MarkedExactFAtRoot parameters ell Q)
    (permutation : NonrootLinePermutation (normalized marked).molecule.1) :=
  definition514MarkedRelabelByNonrootPermutation (normalized marked) permutation

private theorem normalized_qualified
    (marked : Definition514MarkedExactFAtRoot parameters ell Q)
    (qualified : Definition514RootDescendsIntoLabels marked.molecule.1 marked.previousLabels) :
    Definition514RootDescendsIntoLabels (normalized marked).molecule.1
      (normalized marked).previousLabels := by
  have selected : (normalized marked).molecule.1.labels.linesLabeledBy
      (normalized marked).previousLabels = marked.molecule.1.labels.linesLabeledBy marked.previousLabels := by
    ext line
    exact ((normalized marked).molecule.1.labels.mem_linesLabeledBy
      (normalized marked).previousLabels line).trans
      ((definition514_mem_previousLabelsUnderLabeling_iff _ _ _ line).trans
        (marked.molecule.1.labels.mem_linesLabeledBy marked.previousLabels line).symm)
  refine ⟨(normalized marked).previousLabels_subset, ?_⟩
  change Definition514RootDescendsInto marked.molecule.1.data
    ((normalized marked).molecule.1.labels.linesLabeledBy (normalized marked).previousLabels)
  rw [selected]
  exact qualified.2

private theorem orbit_qualified
    (marked : Definition514MarkedExactFAtRoot parameters ell Q)
    (qualified : Definition514RootDescendsIntoLabels marked.molecule.1 marked.previousLabels)
    (permutation : NonrootLinePermutation (normalized marked).molecule.1) :
    Definition514RootDescendsIntoLabels (orbitMarked marked permutation).molecule.1
      (orbitMarked marked permutation).previousLabels := by
  have selected : (orbitMarked marked permutation).molecule.1.labels.linesLabeledBy
      (orbitMarked marked permutation).previousLabels =
      (normalized marked).molecule.1.labels.linesLabeledBy (normalized marked).previousLabels := by
    ext line
    exact ((orbitMarked marked permutation).molecule.1.labels.mem_linesLabeledBy
      (orbitMarked marked permutation).previousLabels line).trans
      ((definition514MarkedRelabelByNonrootPermutation_previous_mem_iff
        (normalized marked) permutation line).trans
        ((normalized marked).molecule.1.labels.mem_linesLabeledBy
          (normalized marked).previousLabels line).symm)
  refine ⟨(orbitMarked marked permutation).previousLabels_subset, ?_⟩
  change Definition514RootDescendsInto marked.molecule.1.data
    ((orbitMarked marked permutation).molecule.1.labels.linesLabeledBy
      (orbitMarked marked permutation).previousLabels)
  rw [selected]
  exact (normalized_qualified marked qualified).2

private theorem normalized_root_before
    (marked : Definition514MarkedExactFAtRoot parameters ell Q)
    (normal : Definition514QNormalizedLabelSet marked)
    (root nonroot : marked.molecule.1.data.incidence.Line)
    (isRoot : marked.molecule.1.data.layers.IsRootLine root)
    (notRoot : ¬ marked.molecule.1.data.layers.IsRootLine nonroot) :
    marked.molecule.1.labels root < marked.molecule.1.labels nonroot := by
  have rootLabels := definition57ExactFAtRoot_rootLabelSet_eq marked.molecule
  have rootMember : marked.molecule.1.labels root ∈ Q := by
    exact (Iff.of_eq (congrArg (fun labels : Finset ℕ => marked.molecule.1.labels root ∈ labels)
      rootLabels)).mp ((marked.molecule.1.labels.mem_rootLabelSet _ _).mpr ⟨root, isRoot, rfl⟩)
  have nonrootAbsent : marked.molecule.1.labels nonroot ∉ Q := by
    intro member
    have original : marked.molecule.1.labels nonroot ∈
        marked.molecule.1.labels.rootLabelSet marked.molecule.1.data.layers :=
      (Iff.of_eq (congrArg (fun labels : Finset ℕ => marked.molecule.1.labels nonroot ∈ labels)
        rootLabels)).mpr member
    obtain ⟨line, rootLine, same⟩ := (marked.molecule.1.labels.mem_rootLabelSet _ _).mp original
    exact notRoot (marked.molecule.1.labels.injective same ▸ rootLine)
  have member := (marked.molecule.1.labels.mem_labelSet _).mpr ⟨nonroot, rfl⟩
  rw [normal] at member
  have lower := (Finset.mem_Icc.mp ((Finset.mem_union.mp member).resolve_left nonrootAbsent)).1
  have upper : marked.molecule.1.labels root ≤ Q.sup id := Finset.le_sup (f := id) rootMember
  exact lt_of_le_of_lt upper (lt_of_lt_of_le (Nat.lt_succ_self _) lower)

private theorem orbit_normalized
    (marked : Definition514MarkedExactFAtRoot parameters ell Q)
    (permutation : NonrootLinePermutation (normalized marked).molecule.1) :
    Definition514QNormalizedLabelSet (orbitMarked marked permutation) := by
  change ((normalized marked).molecule.1.relabelByNonrootPermutation permutation).labels.labelSet =
    Q ∪ definition514CanonicalNonrootLabelSet Q marked.molecule.1.data.layers.nonrootLineNumber
  rw [relabelByNonrootPermutation_labelSet]
  exact definition514QNormalizedMarkedExactFAtRoot_isNormalized marked

private def orbitPresentation
    (marked : Definition514MarkedExactFAtRoot parameters ell Q)
    (qualified : Definition514RootDescendsIntoLabels marked.molecule.1 marked.previousLabels)
    (two : 2 ≤ parameters.Lambda)
    (supported : marked.molecule.1.data.IsFull ∧ marked.molecule.1.data.incidence.linkCount = 0)
    (permutation : NonrootLinePermutation (normalized marked).molecule.1) :
    ActualMarkedScalarPresentation (orbitMarked marked permutation) two :=
  actualMarkedScalarPresentation (orbitMarked marked permutation) two
    (normalized_root_before _ (orbit_normalized marked permutation))
    (orbit_qualified marked qualified permutation) supported.1 supported.2

private def presentedScalar
    {marked : Definition514MarkedExactFAtRoot parameters ell Q} {two : 2 ≤ parameters.Lambda}
    (presentation : ActualMarkedScalarPresentation marked two)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (fA : PhasePoint d → ℝ) (previous : Definition514MarkedLabelConfiguration d marked → ℝ)
    (z : Definition514RootLabelConfiguration d Q) : ℝ :=
  let split := actualRealizedPairSplit two presentation.pair
  let roots := actualRealizedPairSplit_hasPaperRoots two presentation.pair
  associatedIntegralEpsilonFactor d presentation.markedNone.molecule.1.data epsilon *
    ∫ nonroot : MoleculeNonrootConfiguration d presentation.markedNone.molecule.1.data,
      markedActualNativeLocalOperator split presentation.small presentation.markedNone.previousLabels
        roots hd positive tau none
        (definition514MarkedEquation542Input d presentation.markedNone fA
          (presentation.pullbackCumulant d previous))
        (assembleMoleculeConfiguration
          (MoleculeDataIso.canonicalNormalizedLineLabeling presentation.markedNone.molecule.1.data)
          ((presentation.noneIso.dataIso.rootConfigurationMeasurableEquiv d).symm
            (definition514RootConfigurationOfLabels d marked z), nonroot))

section ComparePresentations

variable {source target : Definition514MarkedExactFAtRoot parameters ell Q} {two : 2 ≤ parameters.Lambda}
  (first : ActualMarkedScalarPresentation source two)
  (second : ActualMarkedScalarPresentation target two)
  (physical : PhysicalLabeledMoleculeIso source.molecule.1 target.molecule.1)

private def actualIso : MoleculeDataIso first.markedNone.molecule.1.data second.markedNone.molecule.1.data :=
  first.noneIso.dataIso.symm.trans (physical.dataIso.trans second.noneIso.dataIso)

private theorem actualIso_line (line : source.molecule.1.data.incidence.Line) :
    (actualIso first second physical).incidenceIso.lineEquiv
        (first.noneIso.dataIso.incidenceIso.lineEquiv line) =
      second.noneIso.dataIso.incidenceIso.lineEquiv (physical.dataIso.incidenceIso.lineEquiv line) := by
  change second.noneIso.dataIso.incidenceIso.lineEquiv
    (physical.dataIso.incidenceIso.lineEquiv
      (first.noneIso.dataIso.incidenceIso.lineEquiv.symm
        (first.noneIso.dataIso.incidenceIso.lineEquiv line))) = _
  rw [Equiv.symm_apply_apply]

private theorem actualIso_order
    (a b : first.markedNone.molecule.1.data.incidence.Line) :
    second.markedNone.molecule.1.labels ((actualIso first second physical).incidenceIso.lineEquiv a) <
        second.markedNone.molecule.1.labels ((actualIso first second physical).incidenceIso.lineEquiv b) ↔
      first.markedNone.molecule.1.labels a < first.markedNone.molecule.1.labels b := by
  let oldA := first.noneIso.dataIso.incidenceIso.lineEquiv.symm a
  let oldB := first.noneIso.dataIso.incidenceIso.lineEquiv.symm b
  have targetOrder := second.order (physical.dataIso.incidenceIso.lineEquiv oldA)
    (physical.dataIso.incidenceIso.lineEquiv oldB)
  erw [physical.label_map oldA, physical.label_map oldB] at targetOrder
  have sourceOrder := first.order oldA oldB
  have cancelA := first.noneIso.dataIso.incidenceIso.lineEquiv.apply_symm_apply a
  have cancelB := first.noneIso.dataIso.incidenceIso.lineEquiv.apply_symm_apply b
  erw [cancelA, cancelB] at sourceOrder
  exact targetOrder.trans sourceOrder.symm

private theorem actualIso_configuration {d : ℕ}
    (initial : Configuration d second.markedNone.molecule.1.data.incidence.lineCount) :
    first.noneIso.dataIso.configurationEquiv d ((actualIso first second physical).configurationEquiv d initial) =
      physical.dataIso.configurationEquiv d (second.noneIso.dataIso.configurationEquiv d initial) := by
  funext index
  let line : source.molecule.1.data.incidence.Line := Identity.equivFin.symm index
  change initial ((actualIso first second physical).incidenceIso.lineEquiv
      (Identity.equivFin.symm (first.noneIso.dataIso.incidenceIso.lineEquiv line).val)).val =
    initial (second.noneIso.dataIso.incidenceIso.lineEquiv
      (Identity.equivFin.symm (physical.dataIso.incidenceIso.lineEquiv line).val)).val
  have firstCancel := Identity.equivFin.symm_apply_apply
    (first.noneIso.dataIso.incidenceIso.lineEquiv line)
  have physicalCancel := Identity.equivFin.symm_apply_apply (physical.dataIso.incidenceIso.lineEquiv line)
  erw [firstCancel, physicalCancel, actualIso_line first second physical line]

private theorem actualIso_root {d : ℕ} (z : Definition514RootLabelConfiguration d Q) :
    (actualIso first second physical).rootConfigurationMeasurableEquiv d
        ((second.noneIso.dataIso.rootConfigurationMeasurableEquiv d).symm
          (definition514RootConfigurationOfLabels d target z)) =
      (first.noneIso.dataIso.rootConfigurationMeasurableEquiv d).symm
        (definition514RootConfigurationOfLabels d source z) := by
  apply (first.noneIso.dataIso.rootConfigurationMeasurableEquiv d).injective
  have cancel := (first.noneIso.dataIso.rootConfigurationMeasurableEquiv d).apply_symm_apply
    (definition514RootConfigurationOfLabels d source z)
  erw [cancel]
  funext root
  simp only [MoleculeDataIso.rootConfigurationMeasurableEquiv_apply,
    MoleculeDataIso.rootConfigurationMeasurableEquiv_symm_apply]
  have roots : (actualIso first second physical).rootLineEquiv
      (first.noneIso.dataIso.rootLineEquiv root) =
      second.noneIso.dataIso.rootLineEquiv (physical.dataIso.rootLineEquiv root) := by
    apply Subtype.ext
    exact actualIso_line first second physical root.1
  erw [roots, second.noneIso.dataIso.rootLineEquiv.symm_apply_apply]
  unfold definition514RootConfigurationOfLabels
  apply congrArg z
  apply Subtype.ext
  exact physical.label_map root.1

private def physicalMarkedOrderIso
    (previousMap : ∀ line, target.molecule.1.labels (physical.dataIso.incidenceIso.lineEquiv line) ∈
      target.previousLabels ↔ source.molecule.1.labels line ∈ source.previousLabels) :
    Definition514MarkedOrderPreservingIso source target where
  markedIso := { moleculeIso := physical.toLabeledMoleculeIso, previous_mem_map := previousMap }
  order_within_component a b _ order := by
    change target.molecule.1.labels (physical.dataIso.incidenceIso.lineEquiv b) <
      target.molecule.1.labels (physical.dataIso.incidenceIso.lineEquiv a)
    rw [physical.label_map, physical.label_map]
    exact order

private theorem rootLabels_preserving (marked : Definition514MarkedExactFAtRoot parameters ell Q) (d : ℕ) :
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

private theorem ae_presentedScalar_eq
    (previousMap : ∀ line, target.molecule.1.labels (physical.dataIso.incidenceIso.lineEquiv line) ∈
      target.previousLabels ↔ source.molecule.1.labels line ∈ source.previousLabels)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (fA : PhasePoint d → ℝ) (cumulant : Definition514RelabelingCoherentCumulant d) :
    ∀ᵐ z : Definition514RootLabelConfiguration d Q ∂volume,
      presentedScalar second hd positive tau fA (cumulant.value target.previousLabels) z =
        presentedScalar first hd positive tau fA (cumulant.value source.previousLabels) z := by
  let firstSplit := actualRealizedPairSplit two first.pair
  let secondSplit := actualRealizedPairSplit two second.pair
  let firstRoots := actualRealizedPairSplit_hasPaperRoots two first.pair
  let secondRoots := actualRealizedPairSplit_hasPaperRoots two second.pair
  let iso := actualIso first second physical
  let firstInput := definition514MarkedEquation542Input d first.markedNone fA
    (first.pullbackCumulant d (cumulant.value source.previousLabels))
  let secondInput := definition514MarkedEquation542Input d second.markedNone fA
    (second.pullbackCumulant d (cumulant.value target.previousLabels))
  let markedIso := physicalMarkedOrderIso physical previousMap
  have inputs : (fun initial => firstInput (iso.configurationEquiv d initial)) = secondInput := by
    funext initial
    have natural := markedIso.markedEquation542Input_natural d fA
      (cumulant.value source.previousLabels) (second.noneIso.dataIso.configurationEquiv d initial)
    rw [← cumulant.value_eq_pullback markedIso] at natural
    calc
      firstInput (iso.configurationEquiv d initial) =
          definition514MarkedEquation542Input d source fA (cumulant.value source.previousLabels)
            (first.noneIso.dataIso.configurationEquiv d (iso.configurationEquiv d initial)) :=
        first.input_readback d fA (cumulant.value source.previousLabels) _
      _ = definition514MarkedEquation542Input d source fA (cumulant.value source.previousLabels)
          (physical.dataIso.configurationEquiv d (second.noneIso.dataIso.configurationEquiv d initial)) :=
        congrArg _ (actualIso_configuration first second physical initial)
      _ = definition514MarkedEquation542Input d target fA (cumulant.value target.previousLabels)
          (second.noneIso.dataIso.configurationEquiv d initial) := natural.symm
      _ = secondInput initial :=
        (second.input_readback d fA (cumulant.value target.previousLabels) initial).symm
  have natural := ae_markedActualRootIntegral_ordered
    (first := firstSplit) (second := secondSplit)
    first.small second.small first.markedNone.previousLabels second.markedNone.previousLabels
    firstRoots secondRoots none none iso (actualIso_order first second physical) hd positive tau firstInput
  erw [inputs] at natural
  let rootMap := second.noneIso.dataIso.rootConfigurationMeasurableEquiv d
  have preserving := ((second.noneIso.dataIso.measurePreserving_rootConfigurationMeasurableEquiv d).symm
    rootMap).comp (rootLabels_preserving target d)
  filter_upwards [preserving.quasiMeasurePreserving.ae natural] with z equal
  have roots := actualIso_root first second physical z
  erw [roots] at equal
  exact equal.symm

end ComparePresentations

/-- The complete original nonconstant marked orbit, evaluated through actual
sorted `none` presentations. The full/no-link support test leaves the
original factorial and every nonroot permutation intact. -/
def actualMarkedRepresentativeOrbitScalar
    (marked : Definition514MarkedExactFAtRoot parameters ell Q)
    (qualified : Definition514RootDescendsIntoLabels marked.molecule.1 marked.previousLabels)
    (two : 2 ≤ parameters.Lambda)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (fA : PhasePoint d → ℝ) (cumulant : Definition514RelabelingCoherentCumulant d)
    (z : Definition514RootLabelConfiguration d Q) : ℝ :=
  if supported : marked.molecule.1.data.IsFull ∧ marked.molecule.1.data.incidence.linkCount = 0 then
    (∑ permutation : NonrootLinePermutation (normalized marked).molecule.1,
      presentedScalar (orbitPresentation marked qualified two supported permutation)
        hd positive tau fA (cumulant.value (orbitMarked marked permutation).previousLabels) z) /
      (marked.molecule.1.data.layers.nonrootLineNumber.factorial : ℝ)
  else 0

/-- The existing normalized-orbit equivalence reindexes the complete actual
native orbit at almost every ORIGINAL literal root configuration. Only the
primitive marked isomorphism and structural qualification are inputs. -/
theorem ae_actualMarkedRepresentativeOrbitScalar_eq_of_iso
    {source target : Definition514MarkedExactFAtRoot parameters ell Q}
    (iso : Definition514MarkedExactFAtRootIso source target)
    (sourceQualified : Definition514RootDescendsIntoLabels source.molecule.1 source.previousLabels)
    (targetQualified : Definition514RootDescendsIntoLabels target.molecule.1 target.previousLabels)
    (two : 2 ≤ parameters.Lambda)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (fA : PhasePoint d → ℝ) (cumulant : Definition514RelabelingCoherentCumulant d) :
    ∀ᵐ z : Definition514RootLabelConfiguration d Q ∂volume,
      actualMarkedRepresentativeOrbitScalar target targetQualified two hd positive tau fA cumulant z =
        actualMarkedRepresentativeOrbitScalar source sourceQualified two hd positive tau fA cumulant z := by
  have links : target.molecule.1.data.incidence.linkCount = source.molecule.1.data.incidence.linkCount := by
    simpa using (Fintype.card_congr iso.moleculeIso.dataIso.incidenceIso.linkEquiv).symm
  have support : (target.molecule.1.data.IsFull ∧ target.molecule.1.data.incidence.linkCount = 0) ↔
      (source.molecule.1.data.IsFull ∧ source.molecule.1.data.incidence.linkCount = 0) := by
    rw [iso.moleculeIso.dataIso.isFull_iff, links]
  by_cases supported : source.molecule.1.data.IsFull ∧ source.molecule.1.data.incidence.linkCount = 0
  · have targetSupported := support.mpr supported
    let sourceNormal := definition514QNormalizedMarkedExactFAtRoot_isNormalized source
    let targetNormal := definition514QNormalizedMarkedExactFAtRoot_isNormalized target
    let orbitEquiv := iso.qNormalizedIso.normalizedOrbitEquiv sourceNormal targetNormal
    have terms := ae_all_iff.mpr (fun permutation : NonrootLinePermutation (normalized source).molecule.1 =>
      ae_presentedScalar_eq
        (orbitPresentation source sourceQualified two supported permutation)
        (orbitPresentation target targetQualified two targetSupported (orbitEquiv permutation))
        (iso.qNormalizedIso.normalizedOrbitTermPhysicalIso sourceNormal targetNormal permutation)
        (iso.qNormalizedIso.normalizedOrbitTermOrderIso sourceNormal targetNormal permutation).markedIso.previous_mem_map
        hd positive tau fA cumulant)
    filter_upwards [terms] with z equal
    unfold actualMarkedRepresentativeOrbitScalar
    rw [dite_eq_left targetSupported, dite_eq_left supported, iso.moleculeIso.dataIso.nonrootLineNumber_eq]
    apply congrArg (fun numerator : ℝ => numerator /
      (source.molecule.1.data.layers.nonrootLineNumber.factorial : ℝ))
    rw [← Equiv.sum_comp orbitEquiv]
    apply Finset.sum_congr rfl
    intro permutation _
    exact equal permutation
  · have targetUnsupported : ¬ (target.molecule.1.data.IsFull ∧ target.molecule.1.data.incidence.linkCount = 0) :=
      fun inside => supported (support.mp inside)
    exact Filter.Eventually.of_forall (fun _ => by
      rw [actualMarkedRepresentativeOrbitScalar, dite_eq_right targetUnsupported,
        actualMarkedRepresentativeOrbitScalar, dite_eq_right supported])

private theorem existsQualifiedAtRoot
    (retained : {class_ : Definition514AnyRootMarkedExactFClass parameters ell //
      definition514AnyRootMarkedExactFClassRootLabels parameters ell class_ = Q ∧
        Definition514Equation561RetainedClassEligible parameters ell class_}) :
    ∃ marked : Definition514MarkedExactFAtRoot parameters ell Q,
      definition514AnyRootMarkedExactFClass parameters ell ⟨Q, marked⟩ = retained.1 ∧
        Definition514RootDescendsIntoLabels marked.molecule.1 marked.previousLabels := by
  obtain ⟨representative, sameClass, qualified⟩ := retained.2.2
  have sameRoots : representative.rootLabels = Q := by
    calc
      representative.rootLabels = definition514AnyRootMarkedExactFClassRootLabels parameters ell
          (definition514AnyRootMarkedExactFClass parameters ell representative) := rfl
      _ = definition514AnyRootMarkedExactFClassRootLabels parameters ell retained.1 :=
        congrArg (definition514AnyRootMarkedExactFClassRootLabels parameters ell) sameClass
      _ = Q := retained.2.1
  rcases representative with ⟨roots, marked⟩
  dsimp only at sameRoots
  subst roots
  exact ⟨marked, sameClass, qualified⟩

private def qualifiedRepresentative
    (retained : {class_ : Definition514AnyRootMarkedExactFClass parameters ell //
      definition514AnyRootMarkedExactFClassRootLabels parameters ell class_ = Q ∧
        Definition514Equation561RetainedClassEligible parameters ell class_}) :
    Definition514MarkedExactFAtRoot parameters ell Q :=
  Classical.choose (existsQualifiedAtRoot retained)

private theorem qualifiedRepresentative_spec
    (retained : {class_ : Definition514AnyRootMarkedExactFClass parameters ell //
      definition514AnyRootMarkedExactFClassRootLabels parameters ell class_ = Q ∧
        Definition514Equation561RetainedClassEligible parameters ell class_}) :
    definition514AnyRootMarkedExactFClass parameters ell ⟨Q, qualifiedRepresentative retained⟩ = retained.1 ∧
      Definition514RootDescendsIntoLabels (qualifiedRepresentative retained).molecule.1
        (qualifiedRepresentative retained).previousLabels :=
  Classical.choose_spec (existsQualifiedAtRoot retained)

/-- The scalar on the ORIGINAL eligible AnyRoot class domain used by the
nonconstant equation-(5.61) sum. Choice uses its original eligibility
witness, so no arbitrary root-normalization bridge changes the class. -/
def actualEligibleMarkedClassOrbitScalar
    (retained : {class_ : Definition514AnyRootMarkedExactFClass parameters ell //
      definition514AnyRootMarkedExactFClassRootLabels parameters ell class_ = Q ∧
        Definition514Equation561RetainedClassEligible parameters ell class_})
    (two : 2 ≤ parameters.Lambda)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (fA : PhasePoint d → ℝ) (cumulant : Definition514RelabelingCoherentCumulant d) :
    Definition514RootLabelConfiguration d Q → ℝ :=
  actualMarkedRepresentativeOrbitScalar (qualifiedRepresentative retained)
    (qualifiedRepresentative_spec retained).2 two hd positive tau fA cumulant

/-- Every concrete qualified representative reads back the original class
scalar almost everywhere on the SAME Q root measure, including its proved
unsupported zero branches and complete factorial-normalized orbit. -/
theorem ae_actualEligibleMarkedClassOrbitScalar_readback
    (retained : {class_ : Definition514AnyRootMarkedExactFClass parameters ell //
      definition514AnyRootMarkedExactFClassRootLabels parameters ell class_ = Q ∧
        Definition514Equation561RetainedClassEligible parameters ell class_})
    (marked : Definition514MarkedExactFAtRoot parameters ell Q)
    (sameClass : definition514AnyRootMarkedExactFClass parameters ell ⟨Q, marked⟩ = retained.1)
    (qualified : Definition514RootDescendsIntoLabels marked.molecule.1 marked.previousLabels)
    (two : 2 ≤ parameters.Lambda)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (fA : PhasePoint d → ℝ) (cumulant : Definition514RelabelingCoherentCumulant d) :
    ∀ᵐ z : Definition514RootLabelConfiguration d Q ∂volume,
      actualEligibleMarkedClassOrbitScalar retained two hd positive tau fA cumulant z =
        actualMarkedRepresentativeOrbitScalar marked qualified two hd positive tau fA cumulant z := by
  have representatives := sameClass.trans (qualifiedRepresentative_spec retained).1.symm
  obtain ⟨iso⟩ := Quotient.exact representatives
  let markedIso : Definition514MarkedExactFAtRootIso marked (qualifiedRepresentative retained) :=
    { moleculeIso := iso.moleculeIso
      previous_mem_map := iso.previous_mem_map }
  exact ae_actualMarkedRepresentativeOrbitScalar_eq_of_iso markedIso qualified
    (qualifiedRepresentative_spec retained).2 two hd positive tau fA cumulant

/-- The actual presentation used by each literal term of the original complete
orbit average. This exposes the existing construction without choosing a new
representative or changing any term of the average. -/
def actualMarkedRepresentativeOrbitPresentation
    (marked : Definition514MarkedExactFAtRoot parameters ell Q)
    (qualified : Definition514RootDescendsIntoLabels marked.molecule.1 marked.previousLabels)
    (two : 2 ≤ parameters.Lambda)
    (supported : marked.molecule.1.data.IsFull ∧ marked.molecule.1.data.incidence.linkCount = 0)
    (permutation : NonrootLinePermutation
      (definition514QNormalizedMarkedExactFAtRoot marked).molecule.1) :
    ActualMarkedScalarPresentation
      (definition514MarkedRelabelByNonrootPermutation
        (definition514QNormalizedMarkedExactFAtRoot marked) permutation) two :=
  orbitPresentation marked qualified two supported permutation

end

end Boltzmann.HardSphere.Section5ActualAE.Topological
