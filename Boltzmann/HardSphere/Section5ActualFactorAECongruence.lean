module

public import Boltzmann.HardSphere.Section5ActualNextCoherentCumulant
public import Boltzmann.HardSphere.Section5ActualBodyOperatorComposition

/-!
# Factor representatives in the original next-layer scalars

Changing the one-particle factor on a null set changes neither the original
complete marked orbit nor the original single orbit almost everywhere.
Coordinate projections give the actual input equality, the existing forward
null-image consumer transports it through the unchanged signed native
operator, and the original root/nonroot chart gives the root equality.
The coherent endpoint is read back through its already proved raw law.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5ActualAE.Topological

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Statistical
open Definition317ActualGeometricDynamics
open Definition514MarkedExactFAtRootIso
open scoped NNReal BigOperators

noncomputable section

namespace ActualFactorAE

private theorem coordinates {d n : ℕ} {first second : PhasePoint d → ℝ}
    (same : first =ᵐ[volume] second) :
    ∀ᵐ initial : Configuration d n ∂volume, ∀ particle : Fin n,
      first (initial particle) = second (initial particle) :=
  ae_all_iff.mpr (fun particle =>
    (Measure.quasiMeasurePreserving_eval
      (fun _ : Fin n => (volume : Measure (PhasePoint d))) particle).ae same)

private theorem marked_input {parameters : Definition57Parameters} {ell d : ℕ}
    {Q : Finset ℕ} (marked : Definition514MarkedExactFAtRoot parameters ell Q)
    (prior : Definition514MarkedLabelConfiguration d marked → ℝ)
    {first second : PhasePoint d → ℝ} (same : first =ᵐ[volume] second) :
    definition514MarkedEquation542Input d marked first prior =ᵐ[volume]
      definition514MarkedEquation542Input d marked second prior := by
  filter_upwards [coordinates (n := marked.molecule.1.data.incidence.lineCount) same]
    with initial equal
  unfold definition514MarkedEquation542Input
  apply congrArg (fun value : ℝ => value * prior (definition514MarkedLabelConfigurationOfFull d marked initial))
  apply Finset.prod_congr rfl
  intro line _
  by_cases member : marked.molecule.1.labels line ∈ marked.previousLabels
  · simp only [ite_eq_left member]
  · simp only [ite_eq_right member]
    exact equal line.val

section Native

variable {N ell s : ℕ} {parameters : Definition57Parameters} {fits : s ≤ N}
  (split : Definition510Equation525526PhysicalSplitBoundary N ell s parameters fits)
  (small : (definition510RootedTruncatedPenroseData (retainedBaseOriginal split) fits).AllRootComponentsSmall
    parameters.Lambda split.source.2.1.1)
  (H : Finset ℕ) (roots : Definition510Equation525PhysicalSourceHasPaperRoots split.source)
  (part : Option (Definition514SingleRoot ((canonicalSourceSplit split).retainedOwnerMolecule small) H))

private abbrev localData := (definition514ActualComponentOneLayerMolecule
  ((canonicalSourceSplit split).retainedOwnerMolecule small) H part).molecule.data

variable {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)

private theorem native_congr
    (first second : Configuration d (localData split small H part).incidence.lineCount → ℝ)
    (same : first =ᵐ[volume] second) :
    markedActualNativeLocalOperator split small H roots hd positive tau part first =ᵐ[volume]
      markedActualNativeLocalOperator split small H roots hd positive tau part second := by
  let flow := fun initial : Configuration d (localData split small H part).incidence.lineCount =>
    geometricTrajectory (markedActualDeletion split small H roots part)
      Identity.equivFin hd positive tau initial tau.1
  let firstInput : (Configuration d (localData split small H part).incidence.lineCount → ℝ) →
      Configuration d (localData split small H part).incidence.lineCount → ℝ := fun _ => first
  let secondInput : (Configuration d (localData split small H part).incidence.lineCount → ℝ) →
      Configuration d (localData split small H part).incidence.lineCount → ℝ := fun _ => second
  have inputs : ∀ᵐ initial ∂volume, ∀ density, firstInput density initial = secondInput density initial := by
    filter_upwards [same] with initial equal
    exact fun _ => equal
  have transferred := ae_phaseFiberSumReal_comp_congr_of_null_images flow
    (fun bad null => volume_image_alexanderModifiedFlow_of_null hd positive
      (allOGeometricGoverning (markedActualDeletion split small H roots part) Identity.equivFin tau)
      tau.1 null) firstInput secondInput inputs
  filter_upwards [transferred] with output equal
  exact equal (markedActualNativeLocalWeight split small H roots hd positive tau part) (fun _ => 0)

private def rootIntegral
    (density : Configuration d (localData split small H part).incidence.lineCount → ℝ)
    (root : MoleculeRootConfiguration d (localData split small H part)) : ℝ :=
  associatedIntegralEpsilonFactor d (localData split small H part) epsilon *
    ∫ nonroot : MoleculeNonrootConfiguration d (localData split small H part),
      markedActualNativeLocalOperator split small H roots hd positive tau part density
        (assembleMoleculeConfiguration
          (MoleculeDataIso.canonicalNormalizedLineLabeling (localData split small H part))
          (root, nonroot))

private theorem rootIntegral_congr
    (first second : Configuration d (localData split small H part).incidence.lineCount → ℝ)
    (same : first =ᵐ[volume] second) :
    rootIntegral split small H roots part hd positive tau first =ᵐ[volume]
      rootIntegral split small H roots part hd positive tau second := by
  let data := localData split small H part
  let labels := MoleculeDataIso.canonicalNormalizedLineLabeling data
  let chart := moleculeConfigurationSplitMeasurableEquiv d data labels
  haveI : SigmaFinite (volume : Measure (MoleculeRootConfiguration d data)) := Measure.pi.sigmaFinite _
  haveI : SigmaFinite (volume : Measure (MoleculeNonrootConfiguration d data)) := Measure.pi.sigmaFinite _
  have joint := ((measurePreserving_moleculeConfigurationSplitMeasurableEquiv d data labels).symm chart).quasiMeasurePreserving.ae
    (native_congr split small H roots part hd positive tau first second same)
  filter_upwards [Measure.ae_ae_of_ae_prod joint] with root equal
  apply congrArg (fun value : ℝ => associatedIntegralEpsilonFactor d data epsilon * value)
  apply integral_congr_ae
  filter_upwards [equal] with nonroot law
  change markedActualNativeLocalOperator split small H roots hd positive tau part first
      (chart.symm (root, nonroot)) =
    markedActualNativeLocalOperator split small H roots hd positive tau part second
      (chart.symm (root, nonroot)) at law
  simpa only [chart, moleculeConfigurationSplitMeasurableEquiv_symm_apply] using law

end Native

section Presentation

variable {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
  {marked : Definition514MarkedExactFAtRoot parameters ell Q} {two : 2 ≤ parameters.Lambda}
  (presentation : ActualMarkedScalarPresentation marked two)
  {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)

private def presented
    (density : Configuration d presentation.markedNone.molecule.1.data.incidence.lineCount → ℝ)
    (z : Definition514RootLabelConfiguration d Q) : ℝ :=
  rootIntegral (actualRealizedPairSplit two presentation.pair) presentation.small
    presentation.markedNone.previousLabels (actualRealizedPairSplit_hasPaperRoots two presentation.pair)
    none hd positive tau density
    ((presentation.noneIso.dataIso.rootConfigurationMeasurableEquiv d).symm
      (definition514RootConfigurationOfLabels d marked z))

private theorem presented_congr
    (first second : Configuration d presentation.markedNone.molecule.1.data.incidence.lineCount → ℝ)
    (same : first =ᵐ[volume] second) :
    presented presentation hd positive tau first =ᵐ[volume]
      presented presentation hd positive tau second := by
  let rootMap := presentation.noneIso.dataIso.rootConfigurationMeasurableEquiv d
  have preserving := ((presentation.noneIso.dataIso.measurePreserving_rootConfigurationMeasurableEquiv d).symm rootMap).comp
    (definition514RootConfigurationOfLabels_measurePreserving marked d)
  exact preserving.quasiMeasurePreserving.ae
    (rootIntegral_congr (actualRealizedPairSplit two presentation.pair) presentation.small
      presentation.markedNone.previousLabels (actualRealizedPairSplit_hasPaperRoots two presentation.pair)
      none hd positive tau first second same)

private def factorPresented (factor : PhasePoint d → ℝ)
    (prior : Definition514MarkedLabelConfiguration d marked → ℝ) :=
  presented presentation hd positive tau
    (definition514MarkedEquation542Input d presentation.markedNone factor
      (presentation.pullbackCumulant d prior))

private theorem factorPresented_congr (first second : PhasePoint d → ℝ)
    (prior : Definition514MarkedLabelConfiguration d marked → ℝ)
    (same : first =ᵐ[volume] second) :
    factorPresented presentation hd positive tau first prior =ᵐ[volume]
      factorPresented presentation hd positive tau second prior :=
  presented_congr presentation hd positive tau _ _
    (marked_input presentation.markedNone (presentation.pullbackCumulant d prior) same)

end Presentation

private theorem representative_congr
    {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    (marked : Definition514MarkedExactFAtRoot parameters ell Q)
    (qualified : Definition514RootDescendsIntoLabels marked.molecule.1 marked.previousLabels)
    (two : 2 ≤ parameters.Lambda) {d : ℕ} (hd : 2 ≤ d)
    {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (first second : PhasePoint d → ℝ) (cumulant : Definition514RelabelingCoherentCumulant d)
    (same : first =ᵐ[volume] second) :
    actualMarkedRepresentativeOrbitScalar marked qualified two hd positive tau first cumulant =ᵐ[volume]
      actualMarkedRepresentativeOrbitScalar marked qualified two hd positive tau second cumulant := by
  by_cases supported : marked.molecule.1.data.IsFull ∧ marked.molecule.1.data.incidence.linkCount = 0
  · have terms := ae_all_iff.mpr (fun permutation : NonrootLinePermutation
        (definition514QNormalizedMarkedExactFAtRoot marked).molecule.1 =>
      factorPresented_congr
        (actualMarkedRepresentativeOrbitPresentation marked qualified two supported permutation)
        hd positive tau first second
        (cumulant.value (definition514MarkedRelabelByNonrootPermutation
          (definition514QNormalizedMarkedExactFAtRoot marked) permutation).previousLabels) same)
    filter_upwards [terms] with z equal
    unfold actualMarkedRepresentativeOrbitScalar
    rw [dite_eq_left supported, dite_eq_left supported]
    apply congrArg (fun numerator : ℝ => numerator /
      (marked.molecule.1.data.layers.nonrootLineNumber.factorial : ℝ))
    exact Finset.sum_congr rfl (fun permutation _ => equal permutation)
  · exact Filter.Eventually.of_forall (fun _ => by
      simp only [actualMarkedRepresentativeOrbitScalar, dite_eq_right supported])

private theorem eligible_congr
    {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    (retained : {class_ : Definition514AnyRootMarkedExactFClass parameters ell //
      definition514AnyRootMarkedExactFClassRootLabels parameters ell class_ = Q ∧
        Definition514Equation561RetainedClassEligible parameters ell class_})
    (two : 2 ≤ parameters.Lambda) {d : ℕ} (hd : 2 ≤ d)
    {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (first second : PhasePoint d → ℝ) (cumulant : Definition514RelabelingCoherentCumulant d)
    (same : first =ᵐ[volume] second) :
    actualEligibleMarkedClassOrbitScalar retained two hd positive tau first cumulant =ᵐ[volume]
      actualEligibleMarkedClassOrbitScalar retained two hd positive tau second cumulant := by
  unfold actualEligibleMarkedClassOrbitScalar
  exact representative_congr _ _ two hd positive tau first second cumulant same

private theorem raw_congr
    {parameters : Definition57Parameters} {ell d : ℕ}
    (two : 2 ≤ parameters.Lambda) (hd : 2 ≤ d)
    {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (first second : PhasePoint d → ℝ) (cumulant : Definition514NormalizedRelabelingCoherentCumulant d)
    (same : first =ᵐ[volume] second) (Q : Finset ℕ) :
    actualNextLayerRawCumulant parameters ell two hd positive tau first cumulant Q =ᵐ[volume]
      actualNextLayerRawCumulant parameters ell two hd positive tau second cumulant Q := by
  letI : Finite {class_ : Definition514AnyRootMarkedExactFClass parameters ell //
      definition514AnyRootMarkedExactFClassRootLabels parameters ell class_ = Q ∧
        Definition514Equation561RetainedClassEligible parameters ell class_} :=
    definition514Equation561EligibleRetainedClass_finite Q
  have each := ae_all_iff.mpr (fun retained :
      {class_ : Definition514AnyRootMarkedExactFClass parameters ell //
        definition514AnyRootMarkedExactFClassRootLabels parameters ell class_ = Q ∧
          Definition514Equation561RetainedClassEligible parameters ell class_} =>
    eligible_congr retained two hd positive tau first second cumulant.coherent same)
  filter_upwards [each] with root equal
  exact tsum_congr equal

private theorem single_labels_preserving (d : ℕ) :
    MeasurePreserving (fun phase : PhasePoint d =>
      (fun _ : {label : ℕ // label ∈ Finset.Icc 1 1} => phase)) := by
  letI : Unique {label : ℕ // label ∈ Finset.Icc 1 1} :=
    { default := ⟨1, by simp⟩
      uniq := fun label => Subtype.ext
        (Nat.le_antisymm (Finset.mem_Icc.mp label.2).2 (Finset.mem_Icc.mp label.2).1) }
  exact (volume_preserving_funUnique {label : ℕ // label ∈ Finset.Icc 1 1}
    (PhasePoint d)).symm (MeasurableEquiv.funUnique _ _)

private theorem tensor_presentation_congr
    {parameters : Definition57Parameters} {ell : ℕ}
    {marked : Definition514MarkedExactFAtRoot parameters ell (Finset.Icc 1 1)}
    {two : 2 ≤ parameters.Lambda} (presentation : ActualMarkedScalarPresentation marked two)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (first second : PhasePoint d → ℝ) (same : first =ᵐ[volume] second) :
    (fun phase : PhasePoint d => rootIntegral (actualRealizedPairSplit two presentation.pair)
      presentation.small presentation.markedNone.previousLabels
      (actualRealizedPairSplit_hasPaperRoots two presentation.pair) none hd positive tau
      (fun initial => ∏ line : presentation.markedNone.molecule.1.data.incidence.Line,
        first (initial line.val)) (fun _ => phase)) =ᵐ[volume]
    (fun phase : PhasePoint d => rootIntegral (actualRealizedPairSplit two presentation.pair)
      presentation.small presentation.markedNone.previousLabels
      (actualRealizedPairSplit_hasPaperRoots two presentation.pair) none hd positive tau
      (fun initial => ∏ line : presentation.markedNone.molecule.1.data.incidence.Line,
        second (initial line.val)) (fun _ => phase)) := by
  have inputs : (fun initial : Configuration d presentation.markedNone.molecule.1.data.incidence.lineCount =>
      ∏ line : presentation.markedNone.molecule.1.data.incidence.Line, first (initial line.val)) =ᵐ[volume]
      (fun initial => ∏ line : presentation.markedNone.molecule.1.data.incidence.Line,
        second (initial line.val)) := by
    filter_upwards [coordinates same] with initial equal
    exact Finset.prod_congr rfl (fun line _ => equal line.val)
  have native := (single_labels_preserving d).quasiMeasurePreserving.ae
    (presented_congr presentation hd positive tau _ _ inputs)
  have rootRead (phase : PhasePoint d) :
      (presentation.noneIso.dataIso.rootConfigurationMeasurableEquiv d).symm
        (definition514RootConfigurationOfLabels d marked (fun _ => phase)) = fun _ => phase := by
    apply (presentation.noneIso.dataIso.rootConfigurationMeasurableEquiv d).injective
    rw [MeasurableEquiv.apply_symm_apply]
    funext root
    exact (presentation.noneIso.dataIso.rootConfigurationMeasurableEquiv_apply d (fun _ => phase) root).symm
  filter_upwards [native] with phase equal
  dsimp only [presented] at equal
  erw [rootRead phase] at equal
  exact equal

private theorem single_row_congr
    {parameters : Definition57Parameters} {ell : ℕ}
    (M : Definition57ExactF parameters ell 1) (two : 2 ≤ parameters.Lambda)
    (supported : M.1.data.IsFull ∧ M.1.data.incidence.linkCount = 0)
    (permutation : NonrootLinePermutation
      (definition514QNormalizedMarkedExactFAtRoot
        (show Definition514MarkedExactFAtRoot parameters ell (Finset.Icc 1 1) from
          ⟨⟨M.1, (definition57ExactIsFRepresentativeAtRoot_Icc_iff parameters ell 1 M.1).mpr M.2⟩,
            M.1.labels.labelSet, Finset.Subset.refl _⟩)).molecule.1)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (first second : PhasePoint d → ℝ) (same : first =ᵐ[volume] second) :
    actualSingleOrbitTensorRow M two supported permutation hd positive tau first =ᵐ[volume]
      actualSingleOrbitTensorRow M two supported permutation hd positive tau second := by
  unfold actualSingleOrbitTensorRow
  exact tensor_presentation_congr _ hd positive tau first second same

private theorem single_representative_congr
    {parameters : Definition57Parameters} {ell : ℕ}
    (M : Definition57ExactF parameters ell 1) (two : 2 ≤ parameters.Lambda)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (first second : PhasePoint d → ℝ) (same : first =ᵐ[volume] second) :
    actualSingleRepresentativeOrbitScalar M two hd positive tau first =ᵐ[volume]
      actualSingleRepresentativeOrbitScalar M two hd positive tau second := by
  by_cases supported : M.1.data.IsFull ∧ M.1.data.incidence.linkCount = 0
  · have terms := ae_all_iff.mpr (fun permutation =>
      single_row_congr M two supported permutation hd positive tau first second same)
    filter_upwards [terms] with phase equal
    rw [actualSingleRepresentativeOrbitScalar_eq_average M two supported hd positive tau first,
      actualSingleRepresentativeOrbitScalar_eq_average M two supported hd positive tau second]
    exact congrArg (fun numerator : ℝ => numerator / (M.1.data.layers.nonrootLineNumber.factorial : ℝ))
      (Finset.sum_congr rfl (fun permutation _ => equal permutation))
  · exact Filter.Eventually.of_forall (fun _ => by
      unfold actualSingleRepresentativeOrbitScalar actualMarkedRepresentativeOrbitScalar
      split_ifs with support
      · exact (supported support).elim
      · rfl)

end ActualFactorAE

/-- Replacing only the one-particle factor by an AE-equal function preserves
the original normalized next cumulant on every original literal root volume.
Both coherent values are identified with their unchanged raw class sums;
input L1 supplies those identifications. The prior cumulant is the same. -/
theorem ae_actualNextLayerCoherentCumulant_factor_congr
    {parameters : Definition57Parameters} {ell d : ℕ}
    (two : 2 ≤ parameters.Lambda) (hd : 2 ≤ d)
    {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (first second : PhasePoint d → ℝ) (cumulant : Definition514NormalizedRelabelingCoherentCumulant d)
    (same : first =ᵐ[volume] second) (ellPositive : 1 ≤ ell)
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
    (factorL1 : Integrable first) (previousL1 : ∀ H, Integrable (cumulant.coherent.value H))
    (Q : Finset ℕ) :
    (actualNextLayerCoherentCumulant (ell := ell) two hd positive tau first cumulant).coherent.value Q =ᵐ[volume]
      (actualNextLayerCoherentCumulant (ell := ell) two hd positive tau second cumulant).coherent.value Q := by
  have firstRead := actualNextLayerCoherentCumulant_ae_eq_raw two hd positive tau first cumulant
    ellPositive f0 finite factorL1 previousL1 Q
  have secondRead := actualNextLayerCoherentCumulant_ae_eq_raw two hd positive tau second cumulant
    ellPositive f0 finite (factorL1.congr same) previousL1 Q
  exact firstRead.trans ((ActualFactorAE.raw_congr two hd positive tau first second cumulant same Q).trans secondRead.symm)

/-- The same factor replacement preserves the actual full T-class sum,
including every original nonroot permutation, factorial, and zero branch. -/
theorem ae_actualNextLayerFactor_congr
    (parameters : Definition57Parameters) (ell : ℕ) (two : 2 ≤ parameters.Lambda)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (first second : PhasePoint d → ℝ) (same : first =ᵐ[volume] second) :
    actualNextLayerFactor parameters ell two hd positive tau first =ᵐ[volume]
      actualNextLayerFactor parameters ell two hd positive tau second := by
  letI : Finite (Definition511T parameters ell) := definition511F_finite
  have each := ae_all_iff.mpr (fun cls : Definition511T parameters ell =>
    ActualFactorAE.single_representative_congr (Quotient.out cls) two hd positive tau first second same)
  filter_upwards [each] with phase equal
  exact tsum_congr equal

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
