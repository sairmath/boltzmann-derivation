module

public import Boltzmann.HardSphere.Section5ActualFullyRetainedRegularGraphSum
public import Boltzmann.HardSphere.Section5ActualRegularAggregateRootCovariance
public import Boltzmann.HardSphere.Section5FullRegularRetainedExpansion
public import Boltzmann.HardSphere.Section5OriginalSourceOperatorBridge

/-!
# The native original regular class aggregate

The original retained-class sum is restricted by its actual particle count,
so its complement is empty. The same restriction is read on every original
creation trace as the proved all-retained graph gate. No current cumulant
symmetry or target class identity is supplied as an input.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5ActualAE.Topological

open Classical MeasureTheory Boltzmann.Molecule
open scoped NNReal BigOperators

noncomputable section

variable {N ell s : ℕ} {parameters : Definition57Parameters} {s_le_N : s ≤ N}
  (two : 2 ≤ parameters.Lambda)

private def nativeCreatedGate
    (cls : Definition510Equation525PhysicalCreatedClass N ell s parameters s_le_N) : Prop :=
  Definition510Equation526PhysicalPairClassIsRegular
      (definition510Equation526PhysicalForwardMap two cls) ∧
    definition537PhysicalRetainedParticleCount
      (definition510Equation517PhysicalPairClassToRetainedClass
        (definition510Equation526PhysicalForwardMap two cls)) = N

private theorem original_trace_regular_iff
    (base : Definition510Equation525PhysicalBase N ell parameters)
    (forest : Definition510SelectionForest (definition510Equation525PhysicalUnderlyingBase base)
      s_le_N parameters.Lambda)
    (cls : Definition510Equation525PhysicalCreatedClass N ell s parameters s_le_N)
    (member : originalForestCreatedClassHasTrace base forest cls) :
    actualFullyRetainedRegularGraphGate (definition510Equation525PhysicalUnderlyingBase base)
      parameters.Lambda s_le_N forest.1 ↔
      nativeCreatedGate two (physicalCreatedClassReroot cls (Finset.Icc 1 s)) := by
  obtain ⟨target, targetClass⟩ := member
  obtain ⟨schedule, ⟨trace⟩⟩ := target.2
  let source : Definition510Equation525PhysicalSourceRepresentative N ell s parameters s_le_N :=
    ⟨base, forest, target⟩
  let moved := physicalSourceReroot source (Finset.Icc 1 s)
  let split := definition510Equation526PhysicalCanonicalSplitBoundary moved two
    (schedule.reroot (Finset.Icc 1 s)) (trace.reroot (Finset.Icc 1 s))
  have projection : definition510Equation526PhysicalSplitCreatedProjection split =
      physicalCreatedClassReroot cls (Finset.Icc 1 s) := by
    rw [← targetClass]
    rfl
  unfold nativeCreatedGate
  rw [← projection, definition510Equation526PhysicalForwardMap_createdProjection]
  exact actualFullyRetainedRegularGraphGate_iff_originalRetained s_le_N split

private theorem paper_regular_pair
    (pair : ActualFullRealizedPair (N := N) (ell := ell) (s_le_N := s_le_N) two) :
    nativeCreatedGate two ((fullCreatedPaperPairEquiv two).symm pair).1 ↔
      actualRealizedPairIsRegular two pair ∧
        definition537PhysicalRetainedParticleCount (actualPairRetainedClass two pair) = N := by
  have forward := congrArg
    (fun result : ActualFullRealizedPair (N := N) (ell := ell) (s_le_N := s_le_N) two => result.1.1)
    ((fullCreatedPaperPairEquiv two).apply_symm_apply pair)
  change definition510Equation526PhysicalForwardMap two
    ((fullCreatedPaperPairEquiv two).symm pair).1 = pair.1.1 at forward
  unfold nativeCreatedGate
  rw [forward]
  exact and_congr (actualRealizedPairIsRegular_iff_printed two pair).symm Iff.rfl

variable {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
  (tau : PositiveLayerWidth)

/-- The original regular graph operator on one normalized physical representative.
This named expression is shared by trace readback and root covariance. -/
def actualNativeRegularGraphOperator
    (representative : NormalizedPhysicalCRepresentative N ell parameters.Lambda parameters.Gamma)
    (density : Definition51FullConfiguration d N → ℝ)
    (output : Definition51FullConfiguration d N) : ℝ :=
  let base := definition510Equation525PhysicalUnderlyingBase representative.1
  phaseFiberSumReal
    (componentGeometricProductFlow hd positive tau (definition55CanonicalIndexedComponentFamily base) tau.1)
    (fun initial => actualFullyRetainedRegularGraphWeight base hd positive parameters.Lambda parameters.Gamma
      tau s_le_N initial * density initial) output

/-- The original created operator selected by its actual rerooted regular gate. -/
def actualNativeRegularTraceValue
    (cls : Definition510Equation525PhysicalCreatedClass N ell s parameters s_le_N)
    (density : Definition51FullConfiguration d N → ℝ)
    (output : Definition51FullConfiguration d N) : ℝ :=
  if nativeCreatedGate two (physicalCreatedClassReroot cls (Finset.Icc 1 s)) then
    physicalCreatedClassOperator hd positive two tau cls density output else 0

private theorem representative_trace_mask_sum
    (representative : NormalizedPhysicalCRepresentative N ell parameters.Lambda parameters.Gamma)
    (cls : Definition510Equation525PhysicalCreatedClass N ell s parameters s_le_N) (value : ℝ) :
    let base := definition510Equation525PhysicalUnderlyingBase representative.1
    (∑ forest ∈ (definition510RootedTruncatedPenroseCertificate base s_le_N parameters.Lambda two).toPenroseMapSpecification.range
      (definition510PossibleOverlapSet base),
      if originalForestCreatedClassHasTrace representative.1 forest cls then value else 0) =
        if ∃ forest, originalForestCreatedClassHasTrace representative.1 forest cls then value else 0 := by
  dsimp only
  by_cases member : ∃ forest, originalForestCreatedClassHasTrace representative.1 forest cls
  · obtain ⟨forest, hasTrace⟩ := member
    rw [ite_eq_left ⟨forest, hasTrace⟩, Finset.sum_eq_single forest]
    · exact ite_eq_left hasTrace
    · intro other _ different
      exact ite_eq_right (fun otherTrace => different
        (originalForestCreatedClassHasTrace_forest_unique representative.1 otherTrace hasTrace))
    · exact fun absent => (absent (originalSelectionForest_mem_range _ two forest)).elim
  · rw [ite_eq_right member]
    apply Finset.sum_eq_zero
    intro forest _
    exact ite_eq_right (fun hasTrace => member ⟨forest, hasTrace⟩)

/-- The actual regular graph operator on any original normalized physical
representative is the disjoint trace mask of the existing created operators.
This also supplies the representative readback needed for root relabeling. -/
theorem ae_actualNativeRegularGraphOperator_eq_traceMask_sum
    (representative : NormalizedPhysicalCRepresentative N ell parameters.Lambda parameters.Gamma) :
    ∀ᵐ output : Definition51FullConfiguration d N ∂volume,
      ∀ density : Definition51FullConfiguration d N → ℝ,
        actualNativeRegularGraphOperator (s_le_N := s_le_N) hd positive tau representative density output =
          ∑' cls : Definition510Equation525PhysicalCreatedClass N ell s parameters s_le_N,
            if ∃ forest, originalForestCreatedClassHasTrace representative.1 forest cls then
              actualNativeRegularTraceValue two hd positive tau cls density output else 0 := by
  unfold actualNativeRegularGraphOperator
  letI := definition510PhysicalCreatedClass_finite (N := N) (ell := ell) (s_le_N := s_le_N) two
  letI := Fintype.ofFinite (Definition510Equation525PhysicalCreatedClass N ell s parameters s_le_N)
  have forests := ae_actualPenroseForestOperator_eq_createdClassSum
    (s_le_N := s_le_N) representative hd positive two tau
  have masks := ae_all_iff.mpr fun forest : Definition510SelectionForest
        (definition510Equation525PhysicalUnderlyingBase representative.1) s_le_N parameters.Lambda =>
      ae_all_iff.mpr fun cls : Definition510Equation525PhysicalCreatedClass N ell s parameters s_le_N =>
        ae_originalForestCreatedClassOperator_eq_masked hd positive two tau representative forest cls
  filter_upwards [forests, masks] with output forestRead maskRead
  intro density
  let base := definition510Equation525PhysicalUnderlyingBase representative.1
  have one (forest : Definition510SelectionForest base s_le_N parameters.Lambda) :
      (if actualFullyRetainedRegularGraphGate base parameters.Lambda s_le_N forest.1 then
        actualPenroseForestOperator base hd positive parameters.Lambda parameters.Gamma
          tau s_le_N two forest density output else 0) =
        ∑' cls : Definition510Equation525PhysicalCreatedClass N ell s parameters s_le_N,
          if originalForestCreatedClassHasTrace representative.1 forest cls then
            actualNativeRegularTraceValue two hd positive tau cls density output else 0 := by
    calc
      _ = ∑' cls : Definition510Equation525PhysicalCreatedClass N ell s parameters s_le_N,
          if actualFullyRetainedRegularGraphGate base parameters.Lambda s_le_N forest.1 then
            originalForestCreatedClassOperator representative hd positive two tau forest cls density output
          else 0 := by
        by_cases small : actualFullyRetainedRegularGraphGate base parameters.Lambda s_le_N forest.1
        · simp only [ite_eq_left small]
          exact (forestRead forest density).2
        · simp only [ite_eq_right small, tsum_zero]
      _ = _ := by
        apply tsum_congr
        intro cls
        rw [maskRead forest cls density]
        by_cases member : originalForestCreatedClassHasTrace representative.1 forest cls
        · rw [ite_eq_left member, ite_eq_left member]
          unfold actualNativeRegularTraceValue
          rw [propext (original_trace_regular_iff two representative.1 forest cls member)]
        · simp only [ite_eq_right member, ite_self]
  rw [← actualFullyRetainedRegularForestOperator_sum_eq_graphOperator base hd positive
    parameters.Lambda parameters.Gamma tau s_le_N two density output]
  calc
    _ = ∑ forest ∈ (definition510RootedTruncatedPenroseCertificate base s_le_N parameters.Lambda two).toPenroseMapSpecification.range
        (definition510PossibleOverlapSet base),
        ∑' cls : Definition510Equation525PhysicalCreatedClass N ell s parameters s_le_N,
          if originalForestCreatedClassHasTrace representative.1 forest cls then
            actualNativeRegularTraceValue two hd positive tau cls density output else 0 :=
      Finset.sum_congr rfl (fun forest _ => one forest)
    _ = ∑' cls : Definition510Equation525PhysicalCreatedClass N ell s parameters s_le_N,
        ∑ forest ∈ (definition510RootedTruncatedPenroseCertificate base s_le_N parameters.Lambda two).toPenroseMapSpecification.range
          (definition510PossibleOverlapSet base),
          if originalForestCreatedClassHasTrace representative.1 forest cls then
            actualNativeRegularTraceValue two hd positive tau cls density output else 0 := by
      simp only [tsum_fintype]
      exact Finset.sum_comm
    _ = _ := tsum_congr fun cls => representative_trace_mask_sum two representative cls _


private theorem ae_graph_eq_base_masks :
    ∀ᵐ output : Definition51FullConfiguration d N ∂volume,
      ∀ (baseClass : NormalizedPhysicalCClass N ell parameters.Lambda parameters.Gamma)
        (density : Definition51FullConfiguration d N → ℝ),
        actualNativeRegularGraphOperator (s_le_N := s_le_N) hd positive tau baseClass.out density output =
          ∑' cls : Definition510Equation525PhysicalCreatedClass N ell s parameters s_le_N,
            if ∃ forest, originalForestCreatedClassHasTrace baseClass.out.1 forest cls then
              actualNativeRegularTraceValue two hd positive tau cls density output else 0 := by
  letI := normalizedPhysicalCClass_countable N ell parameters.Lambda parameters.Gamma
  exact ae_all_iff.mpr fun baseClass =>
    ae_actualNativeRegularGraphOperator_eq_traceMask_sum (s_le_N := s_le_N) two hd positive tau baseClass.out

include two in
private theorem mask_sum_reindex
    (value : Definition510Equation525PhysicalCreatedClass N ell s parameters s_le_N → ℝ) :
    (∑' baseClass : NormalizedPhysicalCClass N ell parameters.Lambda parameters.Gamma,
      ∑' cls : Definition510Equation525PhysicalCreatedClass N ell s parameters s_le_N,
        if originalBaseCreatedClassHasTrace baseClass cls then value cls else 0) =
      ∑' cls : Definition510Equation525PhysicalCreatedClass N ell s parameters s_le_N,
        if ∃ baseClass, originalBaseCreatedClassHasTrace baseClass cls then value cls else 0 := by
  letI := definition510PhysicalCreatedClass_finite (N := N) (ell := ell) (s_le_N := s_le_N) two
  letI := Fintype.ofFinite (Definition510Equation525PhysicalCreatedClass N ell s parameters s_le_N)
  simp only [tsum_fintype]
  rw [Summable.tsum_finsetSum (fun cls _ =>
    (originalBaseCreatedClass_mask_tsum cls (value cls)).1)]
  apply Finset.sum_congr rfl
  intro cls _
  exact (originalBaseCreatedClass_mask_tsum cls (value cls)).2

private theorem trace_mask_predicate_eq
    (baseClass : NormalizedPhysicalCClass N ell parameters.Lambda parameters.Gamma)
    (value : Definition510Equation525PhysicalCreatedClass N ell s parameters s_le_N → ℝ) :
    (∑' cls : Definition510Equation525PhysicalCreatedClass N ell s parameters s_le_N,
      if ∃ forest, originalForestCreatedClassHasTrace baseClass.out.1 forest cls then value cls else 0) =
      ∑' cls : Definition510Equation525PhysicalCreatedClass N ell s parameters s_le_N,
        if originalBaseCreatedClassHasTrace baseClass cls then value cls else 0 := by
  apply tsum_congr
  intro cls
  by_cases trace : originalBaseCreatedClassHasTrace baseClass cls
  · have trace' : ∃ forest, originalForestCreatedClassHasTrace baseClass.out.1 forest cls := trace
    rw [ite_eq_left trace', ite_eq_left trace]
  · have trace' : ¬ ∃ forest, originalForestCreatedClassHasTrace baseClass.out.1 forest cls := trace
    rw [ite_eq_right trace', ite_eq_right trace]

private theorem ae_graph_sum_eq_original_masks :
    ∀ᵐ output : Definition51FullConfiguration d N ∂volume,
      ∀ density : Definition51FullConfiguration d N → ℝ,
        (∑' baseClass : NormalizedPhysicalCClass N ell parameters.Lambda parameters.Gamma,
          actualNativeRegularGraphOperator (s_le_N := s_le_N) hd positive tau baseClass.out density output) =
          ∑' cls : Definition510Equation525PhysicalCreatedClass N ell s parameters s_le_N,
            if ∃ baseClass, originalBaseCreatedClassHasTrace baseClass cls then
              actualNativeRegularTraceValue two hd positive tau cls density output else 0 :=
  (ae_graph_eq_base_masks two hd positive tau (s_le_N := s_le_N)).mono
    (fun output read density =>
      (tsum_congr (fun baseClass => (read baseClass density).trans
        (trace_mask_predicate_eq baseClass
          (fun cls => actualNativeRegularTraceValue two hd positive tau cls density output)))).trans
        (mask_sum_reindex two
          (fun cls => actualNativeRegularTraceValue two hd positive tau cls density output)))

private theorem ae_original_masks_eq_regular_pairs :
    ∀ᵐ output : Definition51FullConfiguration d N ∂volume,
      ∀ density : Definition51FullConfiguration d N → ℝ,
        (∑' cls : Definition510Equation525PhysicalCreatedClass N ell s parameters s_le_N,
          if ∃ baseClass, originalBaseCreatedClassHasTrace baseClass cls then
            actualNativeRegularTraceValue two hd positive tau cls density output else 0) =
          ∑' pair : ActualFullRealizedPair (N := N) (ell := ell) (s_le_N := s_le_N) two,
            if actualRealizedPairIsRegular two pair ∧
                definition537PhysicalRetainedParticleCount (actualPairRetainedClass two pair) = N then
              physicalFullRealizedPairOperator hd positive two tau pair density output else 0 := by
  letI := definition510PhysicalCreatedClass_finite (N := N) (ell := ell) (s_le_N := s_le_N) two
  have reroots := ae_all_iff.mpr fun cls : Definition510Equation525PhysicalCreatedClass N ell s parameters s_le_N =>
    ae_physicalCreatedClassOperator_reroot hd positive two tau cls (Finset.Icc 1 s)
  filter_upwards [reroots] with output rerootRead
  intro density
  let original : Set (Definition510Equation525PhysicalCreatedClass N ell s parameters s_le_N) :=
    {cls | ∃ baseClass, originalBaseCreatedClassHasTrace baseClass cls}
  let value := fun cls : Definition510Equation525PhysicalCreatedClass N ell s parameters s_le_N =>
    if nativeCreatedGate two cls then physicalCreatedClassOperator hd positive two tau cls density output else 0
  let rootsEquiv :
      {cls : Definition510Equation525PhysicalCreatedClass N ell s parameters s_le_N //
        paperRootCreatedClassHasOriginalTrace cls} ≃
      {cls : Definition510Equation525PhysicalCreatedClass N ell s parameters s_le_N //
        physicalCreatedClassIsFull cls ∧ Definition510Equation525PhysicalCreatedClassHasPaperRoots cls} :=
    Equiv.subtypeEquivRight (fun cls => paperRootCreatedClassHasOriginalTrace_iff cls)
  calc
    _ = ∑' cls : original, actualNativeRegularTraceValue two hd positive tau cls.1 density output :=
      (tsum_subtype original (fun cls => actualNativeRegularTraceValue two hd positive tau cls density output)).symm
    _ = ∑' cls : original, value (physicalCreatedClassReroot cls.1 (Finset.Icc 1 s)) := by
      apply tsum_congr
      intro cls
      dsimp only [actualNativeRegularTraceValue, value]
      rw [rerootRead cls.1 density]
    _ = ∑' cls : {cls : Definition510Equation525PhysicalCreatedClass N ell s parameters s_le_N //
        paperRootCreatedClassHasOriginalTrace cls}, value cls.1 :=
      originalCreatedPaperRootEquiv.tsum_eq (fun cls => value cls.1)
    _ = ∑' cls : {cls : Definition510Equation525PhysicalCreatedClass N ell s parameters s_le_N //
        physicalCreatedClassIsFull cls ∧ Definition510Equation525PhysicalCreatedClassHasPaperRoots cls}, value cls.1 :=
      rootsEquiv.tsum_eq (fun cls => value cls.1)
    _ = ∑' pair : ActualFullRealizedPair (N := N) (ell := ell) (s_le_N := s_le_N) two,
        value ((fullCreatedPaperPairEquiv two).symm pair).1 :=
      ((fullCreatedPaperPairEquiv two).symm.tsum_eq (fun cls => value cls.1)).symm
    _ = _ := by
      apply tsum_congr
      intro pair
      dsimp only [value, physicalFullRealizedPairOperator]
      rw [propext (paper_regular_pair two pair)]
      by_cases supported : actualRealizedPairIsRegular two pair ∧
          definition537PhysicalRetainedParticleCount (actualPairRetainedClass two pair) = N
      · simp only [ite_eq_left supported]
      · simp only [ite_eq_right supported]


private def countedOwnPairTerm
    (pair : ActualFullRealizedPair (N := N) (ell := ell) (s_le_N := s_le_N) two)
    (density : Definition51FullConfiguration d N → ℝ) (output : Definition51FullConfiguration d N) : ℝ :=
  if definition537PhysicalRetainedParticleCount (actualPairRetainedClass two pair) = N then
    actualOwnCRegularPairTerm hd positive two tau pair density output else 0

private def countedImageTerm
    (retained : ActualRetainedImage (N := N) (ell := ell) (s_le_N := s_le_N) two)
    (density : Definition51FullConfiguration d N → ℝ) (output : Definition51FullConfiguration d N) : ℝ :=
  if definition537PhysicalRetainedParticleCount retained.1 = N then
    actualRetainedComplementRegularTerm hd positive two tau retained density output else 0

private theorem ae_regular_pairs_eq_native_retained (ellPositive : 1 ≤ ell) :
    ∀ᵐ output : Definition51FullConfiguration d N ∂volume,
      ∀ density : Definition51FullConfiguration d N → ℝ,
        (∑' pair : ActualFullRealizedPair (N := N) (ell := ell) (s_le_N := s_le_N) two,
          if actualRealizedPairIsRegular two pair ∧
              definition537PhysicalRetainedParticleCount (actualPairRetainedClass two pair) = N then
            physicalFullRealizedPairOperator hd positive two tau pair density output else 0) =
          ∑' retained : FullRegularRetainedClass (N := N) (ell := ell) (s := s) (parameters := parameters),
            if definition537PhysicalRetainedParticleCount retained.1 = N then
              fullRegularRetainedComplementTerm (s_le_N := s_le_N) two hd positive tau retained density output else 0 := by
  letI := definition510PhysicalCreatedClass_finite (N := N) (ell := ell) (s_le_N := s_le_N) two
  letI : Finite (ActualFullRealizedPair (N := N) (ell := ell) (s_le_N := s_le_N) two) :=
    Finite.of_surjective (fullCreatedPaperPairEquiv two) (fullCreatedPaperPairEquiv two).surjective
  have factors : ∀ᵐ output : Definition51FullConfiguration d N ∂volume,
      ∀ (pair : ActualFullRealizedPair (N := N) (ell := ell) (s_le_N := s_le_N) two)
        (density : Definition51FullConfiguration d N → ℝ),
        (if actualRealizedPairIsRegular two pair ∧
            definition537PhysicalRetainedParticleCount (actualPairRetainedClass two pair) = N then
          physicalFullRealizedPairOperator hd positive two tau pair density output else 0) =
        (if definition537PhysicalRetainedParticleCount (actualPairRetainedClass two pair) = N then
          actualRegularPairTerm hd positive two tau pair density output else 0) := by
    apply ae_all_iff.mpr
    intro pair
    by_cases counted : definition537PhysicalRetainedParticleCount (actualPairRetainedClass two pair) = N
    · by_cases regular : actualRealizedPairIsRegular two pair
      · filter_upwards [ae_actualRealizedPairOperator_eq_retained_comp_discarded
          two hd positive tau pair regular] with output read
        intro density
        rw [ite_eq_left ⟨regular, counted⟩, ite_eq_left counted]
        simpa only [actualRegularPairTerm, dite_eq_left regular] using read density
      · exact Filter.Eventually.of_forall fun _ _ => by
          rw [ite_eq_right (fun supported => regular supported.1), ite_eq_left counted,
            actualRegularPairTerm, dite_eq_right regular]
    · exact Filter.Eventually.of_forall fun _ _ => by
        rw [ite_eq_right (fun supported => counted supported.2), ite_eq_right counted]
  filter_upwards [factors, ae_actualPairTerms_eq_ownC (ell := ell) (s_le_N := s_le_N) hd positive two tau,
    ae_actualRetainedImage_fiber_collapse (ell := ell) (s_le_N := s_le_N)
      hd positive two tau ellPositive] with output factorRead ownRead fibers
  intro density
  calc
    _ = ∑' pair : ActualFullRealizedPair (N := N) (ell := ell) (s_le_N := s_le_N) two,
        countedOwnPairTerm two hd positive tau pair density output := by
      apply tsum_congr
      intro pair
      rw [factorRead pair density]
      unfold countedOwnPairTerm
      by_cases counted : definition537PhysicalRetainedParticleCount (actualPairRetainedClass two pair) = N
      · rw [ite_eq_left counted, ite_eq_left counted, (ownRead pair density).1]
      · rw [ite_eq_right counted, ite_eq_right counted]
    _ = ∑' retained : ActualRetainedImage (N := N) (ell := ell) (s_le_N := s_le_N) two,
        ∑' other : ActualRetainedFiber two (actualRetainedImageRepresentative two retained),
          countedOwnPairTerm two hd positive tau other.1 density output :=
      actualPair_sum_eq_retained_sum two _
    _ = ∑' retained : ActualRetainedImage (N := N) (ell := ell) (s_le_N := s_le_N) two,
        countedImageTerm two hd positive tau retained density output := by
      apply tsum_congr
      intro retained
      have classes (other : ActualRetainedFiber two (actualRetainedImageRepresentative two retained)) :
          actualPairRetainedClass two other.1 = retained.1 :=
        other.2.trans (actualRetainedImageRepresentative_class two retained)
      unfold countedOwnPairTerm countedImageTerm
      simp_rw [classes]
      by_cases counted : definition537PhysicalRetainedParticleCount retained.1 = N
      · simp only [ite_eq_left counted]
        exact (fibers retained density).1
      · simp only [ite_eq_right counted, tsum_zero]
    _ = _ := by
      apply actualRetainedImage_regular_sum_eq_full_regular_sum
      intro retained irregular
      unfold countedImageTerm
      by_cases counted : definition537PhysicalRetainedParticleCount retained.1 = N
      · rw [ite_eq_left counted]
        unfold actualRetainedComplementRegularTerm
        apply dite_eq_right
        intro regular
        apply irregular
        rw [← actualRetainedImageRepresentative_class two retained]
        exact (actualPairRetainedClass_regular_iff two _).mpr regular
      · exact ite_eq_right counted

/-- The original full regular class aggregate with retained count N is
exactly its all-retained original graph sum, on one output conull set before
all signed densities. The original complementary operator is retained in
the statement; its zero-complement specialization is a later readback. -/
theorem ae_actualNativeRegularClass_sum_eq_graph_sum (ellPositive : 1 ≤ ell) :
    ∀ᵐ output : Definition51FullConfiguration d N ∂volume,
      ∀ density : Definition51FullConfiguration d N → ℝ,
        (∑' retained : FullRegularRetainedClass (N := N) (ell := ell) (s := s) (parameters := parameters),
          if definition537PhysicalRetainedParticleCount retained.1 = N then
            fullRegularRetainedComplementTerm (s_le_N := s_le_N) two hd positive tau retained density output else 0) =
          ∑' baseClass : NormalizedPhysicalCClass N ell parameters.Lambda parameters.Gamma,
            actualNativeRegularGraphOperator (s_le_N := s_le_N) hd positive tau baseClass.out density output := by
  filter_upwards [ae_graph_sum_eq_original_masks two hd positive tau (s_le_N := s_le_N),
    ae_original_masks_eq_regular_pairs two hd positive tau (s_le_N := s_le_N),
    ae_regular_pairs_eq_native_retained two hd positive tau (s_le_N := s_le_N) ellPositive]
    with output graphs pairs retained
  intro density
  exact ((graphs density).trans ((pairs density).trans (retained density))).symm

include two in
private theorem ae_native_graph_chosen_relabel {sigma : Equiv.Perm ℕ}
    (admissible : Definition537AmbientNormalizationPermutation N 0 sigma)
    (roots : Equiv.Perm (Definition510Root s))
    (rootMap : ∀ root, sigma root.1 = (roots root).1)
    (cls : NormalizedPhysicalCClass N ell parameters.Lambda parameters.Gamma) :
    ∀ᵐ output : Definition51FullConfiguration d N ∂volume,
      ∀ density : Definition51FullConfiguration d N → ℝ,
        actualNativeRegularGraphOperator (s_le_N := s_le_N) hd positive tau cls.out density
            (fun label => output (admissible.toParticleLabelPerm label)) =
          actualNativeRegularGraphOperator (s_le_N := s_le_N) hd positive tau
            (actualRegularPhysicalCClassRelabelEquiv admissible cls).out
            (fun initial => density (fun label => initial (admissible.toParticleLabelPerm label))) output := by
  let moved : NormalizedPhysicalCRepresentative N ell parameters.Lambda parameters.Gamma :=
    ⟨definition537RelabelPhysicalBase admissible cls.out.1, cls.out.2⟩
  filter_upwards [ae_actualFullyRetainedRegularGraphOperator_relabel
      (definition510Equation525PhysicalUnderlyingBase cls.out.1)
      hd positive parameters.Lambda parameters.Gamma tau s_le_N admissible roots rootMap,
    ae_actualNativeRegularGraphOperator_eq_traceMask_sum (s_le_N := s_le_N) two hd positive tau moved,
    ae_actualNativeRegularGraphOperator_eq_traceMask_sum (s_le_N := s_le_N) two hd positive tau
      (actualRegularPhysicalCClassRelabelEquiv admissible cls).out] with output relabel first second
  intro density
  have read : actualNativeRegularGraphOperator (s_le_N := s_le_N) hd positive tau cls.out density
      (fun label => output (admissible.toParticleLabelPerm label)) =
      actualNativeRegularGraphOperator (s_le_N := s_le_N) hd positive tau moved
        (fun initial => density (fun label => initial (admissible.toParticleLabelPerm label))) output :=
    relabel density
  refine read.trans ((first _).trans ((tsum_congr fun created => ?_).trans (second _).symm))
  have trace := actualRegularPhysicalCClassRelabel_trace_iff (s_le_N := s_le_N) admissible cls created
  by_cases member : ∃ forest, originalForestCreatedClassHasTrace moved.1 forest created
  · rw [ite_eq_left member, ite_eq_left (trace.mp member)]
  · rw [ite_eq_right member, ite_eq_right (fun found => member (trace.mpr found))]

/-- At each original particle count, the native regular aggregate is
covariant under every permutation of the original paper roots, before ALL
densities. The count=N filter remains present on both sides. -/
theorem ae_actualNativeRegularClass_sum_root_covariance
    (ellPositive : 1 ≤ ell) (roots : Equiv.Perm (Definition510Root s)) :
    ∀ᵐ output : Definition51FullConfiguration d N ∂volume,
      ∀ density : Definition51FullConfiguration d N → ℝ,
        (∑' retained : FullRegularRetainedClass (N := N) (ell := ell) (s := s) (parameters := parameters),
          if definition537PhysicalRetainedParticleCount retained.1 = N then
            fullRegularRetainedComplementTerm (s_le_N := s_le_N) two hd positive tau retained density
              (fun label => output (actualRegularRootParticlePermutation s_le_N roots label)) else 0) =
          ∑' retained : FullRegularRetainedClass (N := N) (ell := ell) (s := s) (parameters := parameters),
            if definition537PhysicalRetainedParticleCount retained.1 = N then
              fullRegularRetainedComplementTerm (s_le_N := s_le_N) two hd positive tau retained
                (fun initial => density (fun label => initial (actualRegularRootParticlePermutation s_le_N roots label)))
                output else 0 := by
  let sigma : Equiv.Perm ℕ :=
    roots.subtypeCongr (Equiv.refl {label : ℕ // label ∉ Finset.Icc 1 s})
  have rootMap (root : Definition510Root s) : sigma root.1 = (roots root).1 :=
    Equiv.Perm.subtypeCongr.left_apply_subtype roots _ root
  have admissible : Definition537AmbientNormalizationPermutation N 0 sigma := {
    fixes_root := by
      intro label member
      have bounds := Finset.mem_Icc.mp member
      omega
    maps_bound := by
      intro label member
      by_cases root : label ∈ Finset.Icc 1 s
      · rw [rootMap ⟨label, root⟩]
        exact Finset.Icc_subset_Icc le_rfl s_le_N (roots ⟨label, root⟩).2
      · rw [Equiv.Perm.subtypeCongr.right_apply roots _ root]
        exact member }
  let P := MeasurableEquiv.piCongrLeft (fun _ : Definition46ParticleLabel N => PhasePoint d)
    (actualRegularRootParticlePermutation s_le_N roots).symm
  have pull (output : Definition51FullConfiguration d N) :
      P output = fun label => output (actualRegularRootParticlePermutation s_le_N roots label) := by
    funext label
    simpa only [P, Equiv.symm_apply_apply] using
      (MeasurableEquiv.piCongrLeft_apply_apply
        (actualRegularRootParticlePermutation s_le_N roots).symm
        (β := fun _ : Definition46ParticleLabel N => PhasePoint d) output
        (actualRegularRootParticlePermutation s_le_N roots label))
  have preserving : MeasurePreserving P volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ : Definition46ParticleLabel N => PhasePoint d)
      (actualRegularRootParticlePermutation s_le_N roots).symm
  letI := normalizedPhysicalCClass_countable N ell parameters.Lambda parameters.Gamma
  have original := ae_actualNativeRegularClass_sum_eq_graph_sum two hd positive tau
    (s_le_N := s_le_N) ellPositive
  have shifted := preserving.quasiMeasurePreserving.ae original
  have every := ae_all_iff.mpr fun cls : NormalizedPhysicalCClass N ell parameters.Lambda parameters.Gamma =>
    ae_native_graph_chosen_relabel two hd positive tau (s_le_N := s_le_N) admissible roots rootMap cls
  filter_upwards [original, shifted, every] with output read moved classRead
  intro density
  have movedRead := moved density
  rw [pull] at movedRead
  rw [movedRead, read]
  calc
    _ = ∑' cls : NormalizedPhysicalCClass N ell parameters.Lambda parameters.Gamma,
        actualNativeRegularGraphOperator (s_le_N := s_le_N) hd positive tau
          (actualRegularPhysicalCClassRelabelEquiv admissible cls).out
          (fun initial => density (fun label => initial (actualRegularRootParticlePermutation s_le_N roots label))) output :=
      tsum_congr fun cls => classRead cls density
    _ = _ := (actualRegularPhysicalCClassRelabelEquiv admissible).tsum_eq (fun cls =>
      actualNativeRegularGraphOperator (s_le_N := s_le_N) hd positive tau cls.out
        (fun initial => density (fun label => initial (actualRegularRootParticlePermutation s_le_N roots label))) output)

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
