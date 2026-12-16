module

public import Boltzmann.HardSphere.Section5ActualAllocatedRootProduct
public import Boltzmann.HardSphere.Section5ActualNextLayerScalars
public import Boltzmann.HardSphere.Section5RegularMarkedClassReindexing
public import Boltzmann.HardSphere.Section5Equation561NonconstantSums

/-!
# The actual class scalars in the outer equation-(5.61) sum

The retained weights are the original eligible AnyRoot class scalars and
the single weights are the original empty-mark T class scalars. The finite
covered decoder and the regular/marked class equivalence are the existing
ones; no orbit constancy or pointwise equation-(5.15) certificate is used.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5ActualAE.Topological

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Statistical
open Definition514MarkedExactFAtRootIso Equation587OriginalClassSections
open scoped BigOperators

noncomputable section

variable {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
  (two : 2 ≤ parameters.Lambda)
  {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
  (fA : PhasePoint d → ℝ) (cumulant : Definition514NormalizedRelabelingCoherentCumulant d)

/-- The actual scalar product attached to one original decoded marked
class. Every factor is evaluated at its literal original root coordinates. -/
def actualEquation561DecodedClassProduct
    (choice : Definition514Equation561IndependentClassChoice parameters ell Q)
    (z : Definition514RootLabelConfiguration d Q) : ℝ :=
  actualEligibleMarkedClassOrbitScalar
      ⟨choice.retainedClass, choice.retainedClass_rootLabels, choice.retainedClass_eligible⟩
      two hd positive tau fA cumulant.coherent
      (fun label => z ⟨label.1, choice.retainedRootLabels_subset label.2⟩) *
    ∏ root : Definition514Equation561DiscardedRoot choice,
      actualSingleClassOrbitScalar (choice.singleClasses root) two hd positive tau fA
        (z ⟨root.1, (Finset.mem_sdiff.mp root.2).1⟩)

private def retainedWeight (z : Definition514RootLabelConfiguration d Q)
    (H : Finset ℕ)
    (retained : {class_ : Definition514AnyRootMarkedExactFClass parameters ell //
      definition514AnyRootMarkedExactFClassRootLabels parameters ell class_ = H ∧
        Definition514Equation561RetainedClassEligible parameters ell class_}) : ℝ :=
  if included : H ⊆ Q then
    actualEligibleMarkedClassOrbitScalar retained two hd positive tau fA cumulant.coherent
      (fun label => z ⟨label.1, included label.2⟩)
  else 0

/-- The actual decoded scalar sum is precisely the next raw cumulant times
the next single factors, summed over all original retained root subsets.
This is the finite outer factorization, with the true class weights. -/
theorem actualEquation561DecodedClassSum_eq_nextLayer
    (z : Definition514RootLabelConfiguration d Q) :
    (∑' marked : Definition514CoveredMarkedExactFAtRootClass parameters ell Q,
      actualEquation561DecodedClassProduct two hd positive tau fA cumulant
        (definition514Equation561MarkedClassChoiceDecoder parameters ell Q marked.1) z) =
      ∑' H : {H : Finset ℕ // H ⊆ Q},
        actualNextLayerRawCumulant parameters ell two hd positive tau fA cumulant H.1
            (fun label => z ⟨label.1, H.2 label.2⟩) *
          ∏ root : {root : ℕ // root ∈ Q \ H.1},
            actualNextLayerFactor parameters ell two hd positive tau fA
              (z ⟨root.1, (Finset.mem_sdiff.mp root.2).1⟩) := by
  have separation := (section5Equation561CoveredDecodedClassSum (ell := ell)
    (retainedWeight two hd positive tau fA cumulant z)
    (fun root single => actualSingleClassOrbitScalar single two hd positive tau fA
      (z root))).2
  calc
    _ = ∑' marked : Definition514CoveredMarkedExactFAtRootClass parameters ell Q,
        let choice := definition514Equation561MarkedClassChoiceDecoder parameters ell Q marked.1
        retainedWeight two hd positive tau fA cumulant z choice.retainedRootLabels
            ⟨choice.retainedClass, choice.retainedClass_rootLabels, choice.retainedClass_eligible⟩ *
          ∏ root : Definition514Equation561DiscardedRoot choice,
            actualSingleClassOrbitScalar (choice.singleClasses root) two hd positive tau fA
              (z ⟨root.1, (Finset.mem_sdiff.mp root.2).1⟩) := by
      apply tsum_congr
      intro marked
      dsimp only
      rw [retainedWeight, dite_eq_left]
      · rfl
      · exact (definition514Equation561MarkedClassChoiceDecoder parameters ell Q marked.1
          ).retainedRootLabels_subset
    _ = _ := by
      refine separation.trans (tsum_congr fun H => ?_)
      simp only [retainedWeight, dite_eq_left H.2, actualNextLayerRawCumulant, actualNextLayerFactor]

/-- The existing covered regular-class/previous-subset equivalence consumes
exactly these actual class weights, including layer one. -/
theorem actualEquation561RegularCoveredClassSum_eq_nextLayer
    (selector : RepresentativeSection parameters ell Q)
    (z : Definition514RootLabelConfiguration d Q) :
    (∑' choice,
      actualEquation561DecodedClassProduct two hd positive tau fA cumulant
        (definition514Equation561MarkedClassChoiceDecoder parameters ell Q
          (section5RegularCoveredMarkedClassEquiv selector choice).1) z) =
      ∑' H : {H : Finset ℕ // H ⊆ Q},
        actualNextLayerRawCumulant parameters ell two hd positive tau fA cumulant H.1
            (fun label => z ⟨label.1, H.2 label.2⟩) *
          ∏ root : {root : ℕ // root ∈ Q \ H.1},
            actualNextLayerFactor parameters ell two hd positive tau fA
              (z ⟨root.1, (Finset.mem_sdiff.mp root.2).1⟩) := by
  exact (section5RegularCoveredMarkedClass_tsum selector
    (fun marked => actualEquation561DecodedClassProduct two hd positive tau fA cumulant
      (definition514Equation561MarkedClassChoiceDecoder parameters ell Q marked.1) z)).trans
        (actualEquation561DecodedClassSum_eq_nextLayer two hd positive tau fA cumulant z)


section ActualSupport

variable {s : ℕ}
  {choice : Definition514Equation561IndependentClassChoice parameters ell (Finset.Icc 1 s)}
  (realization : Definition514Equation561IndependentRHSRealization
    (definition514Equation561IndependentRHSOfClassChoice choice))

private abbrev ordered := definition514Equation561OrderPreservingIndependentRHSRealization realization
private abbrev assembly := definition514Equation561ActualPermutationRobustReconstruction (ordered realization)
private abbrev Supported := (assembly realization).ambient.molecule.1.data.IsFull ∧
  (assembly realization).ambient.molecule.1.data.incidence.linkCount = 0

private theorem supported_of_components
    (supported : ∀ part : Definition514Equation561Component choice,
      (definition514Equation561RealizedMarkedComponent realization part).molecule.1.data.IsFull ∧
        (definition514Equation561RealizedMarkedComponent realization part).molecule.1.data.incidence.linkCount = 0) :
    Supported realization := by
  have orderedSupported (part : Definition514Equation561Component choice) :
      (definition514Equation561RealizedMarkedComponent (ordered realization) part).molecule.1.data.IsFull ∧
        (definition514Equation561RealizedMarkedComponent (ordered realization) part).molecule.1.data.incidence.linkCount = 0 := by
    rw [definition514Equation561OrderPreservingIndependentRHSRealization_component_data]
    exact supported part
  constructor
  · apply ((assembly realization).ambient.molecule.1.data.incidence.isFull_iff_no_fixedEnd).mpr
    intro edge fixed
    obtain ⟨⟨part, localEdge⟩, equal⟩ :=
      (definition514ComponentEdgeFamilyEquiv (assembly realization).ambient.molecule
        (assembly realization).ambient.previousLabels).surjective edge
    have fullPart : (definition514ComponentPart (assembly realization).ambient.molecule
        (assembly realization).ambient.previousLabels part).data.IsFull := by
      cases part with
      | none =>
          exact (assembly realization).retainedIso.moleculeIso.dataIso.isFull_iff.mp
            (orderedSupported none).1
      | some root =>
          exact ((assembly realization).singleIso root).dataIso.isFull_iff.mp
            (orderedSupported (some ((assembly realization).discardedRootEquiv root))).1
    apply ((definition514ComponentPart (assembly realization).ambient.molecule
      (assembly realization).ambient.previousLabels part).data.incidence.isFull_iff_no_fixedEnd.mp
        fullPart) localEdge
    exact (definition514ComponentEdgeFamilyEquiv_edgeForm
      (assembly realization).ambient.molecule (assembly realization).ambient.previousLabels
      ⟨part, localEdge⟩).symm.trans ((congrArg
        (assembly realization).ambient.molecule.1.data.incidence.edgeForm equal).trans fixed)
  · change (definition514Equation561AssembledMolecule (ordered realization)
      ).data.incidence.linkCount = 0
    rw [(definition514Equation561Assembled_rawCounts (ordered realization)).2.2.2.2]
    apply List.sum_eq_zero
    intro count member
    obtain ⟨part, _member, rfl⟩ := List.mem_map.mp member
    cases part with
    | none => exact (orderedSupported none).2
    | some root => exact (orderedSupported (some root)).2

private def retainedClass :
    {class_ : Definition514AnyRootMarkedExactFClass parameters ell //
      definition514AnyRootMarkedExactFClassRootLabels parameters ell class_ =
          realization.retainedRepresentative.rootLabels ∧
        Definition514Equation561RetainedClassEligible parameters ell class_} :=
  ⟨choice.retainedClass, (congrArg
    (definition514AnyRootMarkedExactFClassRootLabels parameters ell)
    realization.retainedClass_eq).symm, choice.retainedClass_eligible⟩

private theorem retained_included : realization.retainedRepresentative.rootLabels ⊆ Finset.Icc 1 s := by
  rw [realization.retainedRootLabels_eq]
  exact choice.retainedRootLabels_subset

private theorem retained_roots_eq {H J R : Finset ℕ} (equal : H = J)
    (retained : Definition514AnyRootMarkedExactFClass parameters ell)
    (roots : definition514AnyRootMarkedExactFClassRootLabels parameters ell retained = H)
    (eligible : Definition514Equation561RetainedClassEligible parameters ell retained)
    (first : H ⊆ R) (second : J ⊆ R) (z : Definition514RootLabelConfiguration d R) :
    actualEligibleMarkedClassOrbitScalar ⟨retained, roots, eligible⟩ two hd positive tau fA cumulant.coherent
        (fun label => z ⟨label.1, first label.2⟩) =
      actualEligibleMarkedClassOrbitScalar ⟨retained, roots.trans equal, eligible⟩
        two hd positive tau fA cumulant.coherent (fun label => z ⟨label.1, second label.2⟩) := by
  subst J
  rfl

private theorem retained_value_eq (z : Definition514RootLabelConfiguration d (Finset.Icc 1 s)) :
    actualEligibleMarkedClassOrbitScalar (retainedClass realization) two hd positive tau fA cumulant.coherent
        (actualAllocatedRetainedRootRestriction realization z) =
      actualEligibleMarkedClassOrbitScalar
        ⟨choice.retainedClass, choice.retainedClass_rootLabels, choice.retainedClass_eligible⟩
        two hd positive tau fA cumulant.coherent
          (fun label => z ⟨label.1, choice.retainedRootLabels_subset label.2⟩) :=
  retained_roots_eq two hd positive tau fA cumulant realization.retainedRootLabels_eq
    choice.retainedClass (retainedClass realization).2.1 choice.retainedClass_eligible
    (retained_included realization) choice.retainedRootLabels_subset z

private theorem ae_decoded_product_zero_of_unsupported (unsupported : ¬ Supported realization) :
    ∀ᵐ z : Definition514RootLabelConfiguration d (Finset.Icc 1 s) ∂volume,
      actualEquation561DecodedClassProduct two hd positive tau fA cumulant choice z = 0 := by
  by_cases retainedSupported : realization.retainedRepresentative.marked.molecule.1.data.IsFull ∧
      realization.retainedRepresentative.marked.molecule.1.data.incidence.linkCount = 0
  · by_cases singleSupported : ∀ root : Definition514Equation561DiscardedRoot choice,
        (realization.singleRepresentatives root).1.data.IsFull ∧
          (realization.singleRepresentatives root).1.data.incidence.linkCount = 0
    · exact (unsupported (supported_of_components realization (fun part => by
        cases part with
        | none => exact retainedSupported
        | some root => exact singleSupported root))).elim
    · obtain ⟨root, bad⟩ := not_forall.mp singleSupported
      have singleZero : ∀ᵐ phase : PhasePoint d ∂volume,
          actualSingleClassOrbitScalar (choice.singleClasses root) two hd positive tau fA phase = 0 := by
        filter_upwards [ae_actualSingleClassOrbitScalar_readback (choice.singleClasses root)
          (realization.singleRepresentatives root) (realization.singleClass_eq root)
          two hd positive tau fA] with phase read
        rw [read]
        unfold actualSingleRepresentativeOrbitScalar actualMarkedRepresentativeOrbitScalar
        split
        · next supported => exact (bad supported).elim
        · rfl
      have pulled := (Measure.quasiMeasurePreserving_eval
        (fun _ : {label : ℕ // label ∈ Finset.Icc 1 s} => (volume : Measure (PhasePoint d)))
        ⟨root.1, (Finset.mem_sdiff.mp root.2).1⟩).ae singleZero
      filter_upwards [pulled] with z zero
      unfold actualEquation561DecodedClassProduct
      rw [Finset.prod_eq_zero (Finset.mem_univ root) zero, mul_zero]
  · have retainedZero : ∀ᵐ phases :
        Definition514RootLabelConfiguration d realization.retainedRepresentative.rootLabels ∂volume,
        actualEligibleMarkedClassOrbitScalar (retainedClass realization)
          two hd positive tau fA cumulant.coherent phases = 0 := by
      filter_upwards [ae_actualEligibleMarkedClassOrbitScalar_readback (retainedClass realization)
        realization.retainedRepresentative.marked realization.retainedClass_eq realization.retainedQualified
        two hd positive tau fA cumulant.coherent] with phases read
      rw [read, actualMarkedRepresentativeOrbitScalar, dite_eq_right retainedSupported]
    have pulled := (actualRootRestriction_quasiMeasurePreserving
      (d := d) (retained_included realization)).ae retainedZero
    filter_upwards [pulled] with z zero
    have retainedZero' := (retained_value_eq two hd positive tau fA cumulant realization z).symm.trans zero
    unfold actualEquation561DecodedClassProduct
    rw [retainedZero', zero_mul]

/-- The complete actual allocated average equals the original decoded class
product without a new support hypothesis. The unsupported branch is zero
because a genuine independent component has its original unsupported scalar. -/
theorem ae_actualAllocatedRootOrbitAverage_eq_decodedClassProduct :
    ∀ᵐ z : Definition514RootLabelConfiguration d (Finset.Icc 1 s) ∂volume,
      actualAllocatedRootOrbitAverage realization two hd positive tau fA cumulant.coherent z =
        actualEquation561DecodedClassProduct two hd positive tau fA cumulant choice z := by
  by_cases supported : Supported realization
  · filter_upwards [ae_actualAllocatedRootOrbitAverage_eq_classes
      realization two hd positive tau fA cumulant.coherent] with z read
    rw [ite_eq_left supported] at read
    refine read.trans ?_
    exact congrArg (fun value : ℝ => value *
      ∏ root : Definition514Equation561DiscardedRoot choice,
        actualSingleClassOrbitScalar (choice.singleClasses root) two hd positive tau fA
          (z ⟨root.1, (Finset.mem_sdiff.mp root.2).1⟩))
      (retained_value_eq two hd positive tau fA cumulant realization z)
  · filter_upwards [ae_actualAllocatedRootOrbitAverage_eq_classes
      realization two hd positive tau fA cumulant.coherent,
      ae_decoded_product_zero_of_unsupported two hd positive tau fA cumulant realization supported]
      with z read zero
    rw [ite_eq_right supported] at read
    exact read.trans zero.symm

end ActualSupport


section OriginalClasses

variable {s : ℕ}

private abbrev Anchor (cls : Definition511F parameters ell s) :=
  Definition537PhysicalRegularTailPlacementAnchor cls
    (definition537PhysicalRegularNormalizedAdmissibleTailSubset
      (definition537Definition511FParticleCount cls - s) cls le_rfl)

private def anchorRepresentative (cls : Definition511F parameters ell s) (anchor : Anchor cls) :
    Definition57ExactFAtRoot parameters ell (Finset.Icc 1 s) :=
  ⟨anchor.representative.1,
    (definition57ExactIsFRepresentativeAtRoot_Icc_iff parameters ell s anchor.representative.1).mpr
      anchor.regular.1⟩

private def anchorSection : RepresentativeSection parameters ell (Finset.Icc 1 s) where
  choose := fun cls =>
    if present : Nonempty (Anchor (definition511FAtRootIccEquiv parameters ell s cls)) then
      anchorRepresentative _ (Classical.choice present)
    else Quotient.out cls
  class_choose := by
    intro cls
    split
    · next present =>
        apply (definition511FAtRootIccEquiv parameters ell s).injective
        rw [definition511FAtRootIccEquiv_mk]
        exact (Classical.choice present).definition511_eq
    · exact Quotient.out_eq cls

private theorem anchor_exists_of_no_links
    (marked : Definition514MarkedExactFAtRoot parameters ell (Finset.Icc 1 s))
    (noLinks : marked.molecule.1.data.incidence.linkCount = 0) :
    Nonempty (Anchor (definition511FClass parameters ell s
      (definition57ExactFAtRootIccEquiv parameters ell s marked.molecule))) := by
  let cls := definition511FClass parameters ell s
    (definition57ExactFAtRootIccEquiv parameters ell s marked.molecule)
  let normalized := definition514QNormalizedMarkedExactFAtRoot marked
  have normal : normalized.molecule.1.labels.labelSet =
      Finset.Icc 1 normalized.molecule.1.data.incidence.particleLineNumber :=
    (definition514QNormalizedLabelSet_iff_remark513_of_Icc normalized).mp
      (definition514QNormalizedMarkedExactFAtRoot_isNormalized marked)
  have count : normalized.molecule.1.data.incidence.particleLineNumber =
      definition537Definition511FParticleCount cls := by
    rfl
  have rootBound := definition537_rootIndex_le_definition511FParticleCount cls
  have physical : Definition57PhysicalExactIsFRepresentative parameters ell s normalized.molecule.1 :=
    ⟨normalized.molecule.2, noLinks⟩
  let representative : Definition510Equation517PhysicalRetainedRepresentative
      (s + (definition537Definition511FParticleCount cls - s)) ell s parameters :=
    ⟨normalized.molecule.1, Or.inl physical, by
      rw [normal, count]
      apply Finset.Icc_subset_Icc_right
      omega⟩
  refine ⟨{
    representative := representative
    regular := physical
    definition511_eq := ?_
    tailSubset_eq := ?_ }⟩
  · rw [definition510Equation517PhysicalRegularRetainedClassToDefinition511F_mk]
    apply (definition511FClass_eq_iff parameters ell s _ _).mpr
    exact ⟨(definition514QNormalizationMarkedIso marked).moleculeIso.symm⟩
  · change definition537PhysicalNonrootTailSubset
        (definition510Equation517PhysicalRetainedClass representative) =
      definition537NormalizedTailSubset (definition537Definition511FParticleCount cls - s)
        (definition537Definition511FParticleCount cls) s le_rfl
    ext index
    rw [definition537_mem_physicalNonrootTailSubset_iff, definition537_mem_normalizedTailSubset_iff]
    change s + 1 + index.1 ∈ normalized.molecule.1.labels.labelSet ↔ _
    rw [normal, count]
    simp only [Finset.mem_Icc]
    omega

private theorem no_links_covered
    (marked : Definition514MarkedExactFAtRoot parameters ell (Finset.Icc 1 s))
    (noLinks : marked.molecule.1.data.incidence.linkCount = 0) :
    Definition514MarkedInitialLinksCovered marked := by
  intro link
  have impossible : (Identity.equivFin link).val < 0 := by
    have bound := (Identity.equivFin link).isLt
    change (Identity.equivFin link).val < marked.molecule.1.data.incidence.linkCount at bound
    exact Nat.lt_of_lt_of_eq bound noLinks
  omega

private abbrev markedRealization
    (marked : Definition514MarkedExactFAtRoot parameters ell (Finset.Icc 1 s)) :=
  definition514Equation561IndependentRHSRealizationOf
    (definition514Equation561IndependentRHSOfClassChoice
      (definition514Equation561ForwardClassChoice marked))

private def coveredAssemblyIso
    (marked : Definition514MarkedExactFAtRoot parameters ell (Finset.Icc 1 s))
    (covered : Definition514MarkedInitialLinksCovered marked) :
    Definition514MarkedExactFAtRootIso
      (assembly (markedRealization marked)).ambient marked :=
  definition514MarkedIsoOfEqualClassChoiceOfInternalLinkCoverage
    (assembly (markedRealization marked)).ambient marked
    (definition514Equation561ActualAssembly_forwardClassChoice_eq
      (ordered (markedRealization marked)))
    (definition514Equation561ActualPermutationRobustReconstruction_links_internal
      (ordered (markedRealization marked))) covered

private theorem ae_absent_marked_zero
    (marked : Definition514MarkedExactFAtRoot parameters ell (Finset.Icc 1 s))
    (covered : Definition514MarkedInitialLinksCovered marked)
    (absent : ¬ Nonempty (Anchor (definition511FClass parameters ell s
      (definition57ExactFAtRootIccEquiv parameters ell s marked.molecule)))) :
    ∀ᵐ z : Definition514RootLabelConfiguration d (Finset.Icc 1 s) ∂volume,
      actualEquation561DecodedClassProduct two hd positive tau fA cumulant
        (definition514Equation561ForwardClassChoice marked) z = 0 := by
  apply ae_decoded_product_zero_of_unsupported two hd positive tau fA cumulant (markedRealization marked)
  intro supported
  apply absent
  apply anchor_exists_of_no_links marked
  have count : (assembly (markedRealization marked)).ambient.molecule.1.data.incidence.linkCount =
      marked.molecule.1.data.incidence.linkCount := by
    simpa using Fintype.card_congr
      (coveredAssemblyIso marked covered).moleculeIso.dataIso.incidenceIso.linkEquiv
  exact count.symm.trans supported.2


private def selectedMarked
    (selector : RepresentativeSection parameters ell (Finset.Icc 1 s))
    (cls : Definition511FAtRoot parameters ell (Finset.Icc 1 s))
    (H : {H : Finset ℕ // H ∈ (selector.choose cls).1.labels.labelSet.powerset}) :
    Definition514MarkedExactFAtRoot parameters ell (Finset.Icc 1 s) where
  molecule := selector.choose cls
  previousLabels := H.1
  previousLabels_subset := Finset.mem_powerset.mp H.2

private def markedClassWeight
    (marked : Definition514MarkedExactFAtRootClass parameters ell (Finset.Icc 1 s))
    (z : Definition514RootLabelConfiguration d (Finset.Icc 1 s)) : ℝ :=
  if Definition514MarkedInitialLinksCoveredClass parameters ell (Finset.Icc 1 s) marked then
    actualEquation561DecodedClassProduct two hd positive tau fA cumulant
      (definition514Equation561MarkedClassChoiceDecoder parameters ell (Finset.Icc 1 s) marked) z
  else 0

private def previousWeight
    (selector : RepresentativeSection parameters ell (Finset.Icc 1 s))
    (cls : Definition511FAtRoot parameters ell (Finset.Icc 1 s))
    (H : {H : Finset ℕ // H ∈ (selector.choose cls).1.labels.labelSet.powerset})
    (z : Definition514RootLabelConfiguration d (Finset.Icc 1 s)) : ℝ :=
  markedClassWeight two hd positive tau fA cumulant
    (definition514MarkedExactFAtRootClass parameters ell (Finset.Icc 1 s)
      (selectedMarked selector cls H)) z

private def representativePreviousSum
    (M : Definition57ExactFAtRoot parameters ell (Finset.Icc 1 s))
    (z : Definition514RootLabelConfiguration d (Finset.Icc 1 s)) : ℝ :=
  ∑' H : {H : Finset ℕ // H ∈ M.1.labels.labelSet.powerset},
    markedClassWeight two hd positive tau fA cumulant
      (definition514MarkedExactFAtRootClass parameters ell (Finset.Icc 1 s)
        { molecule := M, previousLabels := H.1,
          previousLabels_subset := Finset.mem_powerset.mp H.2 }) z

private theorem previous_sum_eq_tsum
    (selector : RepresentativeSection parameters ell (Finset.Icc 1 s))
    (cls : Definition511FAtRoot parameters ell (Finset.Icc 1 s))
    (z : Definition514RootLabelConfiguration d (Finset.Icc 1 s)) :
    (∑ H : {H : Finset ℕ // H ∈ (selector.choose cls).1.labels.labelSet.powerset},
      previousWeight two hd positive tau fA cumulant selector cls H z) =
      representativePreviousSum two hd positive tau fA cumulant (selector.choose cls) z :=
  (tsum_fintype _).symm

private theorem previous_sum_eq_nextLayer
    (selector : RepresentativeSection parameters ell (Finset.Icc 1 s))
    (z : Definition514RootLabelConfiguration d (Finset.Icc 1 s)) :
    (∑' cls : Definition511FAtRoot parameters ell (Finset.Icc 1 s),
      ∑ H : {H : Finset ℕ // H ∈ (selector.choose cls).1.labels.labelSet.powerset},
        previousWeight two hd positive tau fA cumulant selector cls H z) =
      ∑' H : {H : Finset ℕ // H ⊆ Finset.Icc 1 s},
        actualNextLayerRawCumulant parameters ell two hd positive tau fA cumulant H.1
            (fun label => z ⟨label.1, H.2 label.2⟩) *
          ∏ root : {root : ℕ // root ∈ Finset.Icc 1 s \ H.1},
            actualNextLayerFactor parameters ell two hd positive tau fA
              (z ⟨root.1, (Finset.mem_sdiff.mp root.2).1⟩) := by
  calc
    _ = ∑' marked : Definition514MarkedExactFAtRootClass parameters ell (Finset.Icc 1 s),
        let choice := (section5RegularMarkedClassEquiv selector).symm marked
        previousWeight two hd positive tau fA cumulant selector choice.1 choice.2 z :=
      section5RegularMarkedClass_tsum selector (fun cls H =>
        previousWeight two hd positive tau fA cumulant selector cls H z)
    _ = ∑' marked : Definition514MarkedExactFAtRootClass parameters ell (Finset.Icc 1 s),
        markedClassWeight two hd positive tau fA cumulant marked z := by
      apply tsum_congr
      intro marked
      change markedClassWeight two hd positive tau fA cumulant
        (section5RegularMarkedClassEquiv selector ((section5RegularMarkedClassEquiv selector).symm marked)) z = _
      rw [Equiv.apply_symm_apply]
    _ = ∑' marked : Definition514CoveredMarkedExactFAtRootClass parameters ell (Finset.Icc 1 s),
        actualEquation561DecodedClassProduct two hd positive tau fA cumulant
          (definition514Equation561MarkedClassChoiceDecoder parameters ell (Finset.Icc 1 s) marked.1) z :=
      (tsum_subtype (Definition514MarkedInitialLinksCoveredClass parameters ell (Finset.Icc 1 s))
        (fun marked => actualEquation561DecodedClassProduct two hd positive tau fA cumulant
          (definition514Equation561MarkedClassChoiceDecoder parameters ell (Finset.Icc 1 s) marked) z)).symm
    _ = _ := actualEquation561DecodedClassSum_eq_nextLayer two hd positive tau fA cumulant z

private theorem ae_anchor_average_eq_decoded
    (cls : Definition511F parameters ell s) (anchor : Anchor cls)
    (H : {H : Finset ℕ // H ∈ anchor.representative.1.labels.labelSet.powerset}) :
    ∀ᵐ head : Configuration d s ∂volume,
      actualRegularAnchorAssemblyProductAverage cls anchor H two hd positive tau fA cumulant head =
        actualEquation561DecodedClassProduct two hd positive tau fA cumulant
          (definition514Equation561ForwardClassChoice (actualRegularAnchorMarked cls anchor H))
          ((paperConfigurationMeasurableEquiv d s).symm head) := by
  have pulled := ((measurePreserving_paperConfigurationToConfiguration d s).symm
    (paperConfigurationMeasurableEquiv d s)).quasiMeasurePreserving.ae
      (ae_actualAllocatedRootOrbitAverage_eq_decodedClassProduct two hd positive tau fA cumulant
        (actualRegularAnchorIndependentRealization cls anchor H))
  filter_upwards [ae_actualRegularAnchorAssemblyProductAverage_eq_rootOrbit
    two hd positive tau cls anchor H fA cumulant, pulled] with head anchorRead componentRead
  exact anchorRead.trans componentRead

private theorem ae_original_class_eq_previous_sum
    (cls : Definition511FAtRoot parameters ell (Finset.Icc 1 s))
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
    (factorL1 : Integrable fA)
    (previousL1 : ∀ previous, Integrable (cumulant.coherent.value previous)) :
    ∀ᵐ head : Configuration d s ∂volume,
      actualRegularClassMarkedProducts two hd positive tau
          (definition511FAtRootIccEquiv parameters ell s cls) fA cumulant head =
        ∑ H : {H : Finset ℕ // H ∈ ((anchorSection (parameters := parameters) (ell := ell) (s := s)).choose cls).1.labels.labelSet.powerset},
          previousWeight two hd positive tau fA cumulant anchorSection cls H
            ((paperConfigurationMeasurableEquiv d s).symm head) := by
  let original := definition511FAtRootIccEquiv parameters ell s cls
  by_cases present : Nonempty (Anchor (definition511FAtRootIccEquiv parameters ell s cls))
  · let anchor : Anchor original := Classical.choice present
    have each := ae_all_iff.mpr (fun H : {H : Finset ℕ // H ∈ anchor.representative.1.labels.labelSet.powerset} =>
      ae_anchor_average_eq_decoded two hd positive tau fA cumulant original anchor H)
    filter_upwards [ae_actualRegularClassMarkedProducts_eq_assemblySum two hd positive tau original
      f0 finite fA factorL1 cumulant previousL1, each] with head sourceRead rowRead
    rw [dite_eq_left present] at sourceRead
    change actualRegularClassMarkedProducts two hd positive tau original fA cumulant head =
      ∑ H : {H : Finset ℕ // H ∈ anchor.representative.1.labels.labelSet.powerset},
        actualRegularAnchorAssemblyProductAverage original anchor H two hd positive tau fA cumulant head
      at sourceRead
    have sourceTsum : actualRegularClassMarkedProducts two hd positive tau original fA cumulant head =
        ∑' H : {H : Finset ℕ // H ∈ anchor.representative.1.labels.labelSet.powerset},
          actualRegularAnchorAssemblyProductAverage original anchor H two hd positive tau fA cumulant head :=
      sourceRead.trans (tsum_fintype _).symm
    rw [previous_sum_eq_tsum two hd positive tau fA cumulant]
    have selected : (anchorSection (parameters := parameters) (ell := ell) (s := s)).choose cls =
        anchorRepresentative original anchor := dite_eq_left present
    rw [selected]
    unfold representativePreviousSum
    refine sourceTsum.trans ?_
    apply tsum_congr
    intro H
    have covered : Definition514MarkedInitialLinksCovered (actualRegularAnchorMarked original anchor H) :=
      no_links_covered _ anchor.regular.2
    change actualRegularAnchorAssemblyProductAverage original anchor H two hd positive tau fA cumulant head =
      markedClassWeight two hd positive tau fA cumulant
        (definition514MarkedExactFAtRootClass parameters ell (Finset.Icc 1 s)
          (actualRegularAnchorMarked original anchor H)) _
    rw [markedClassWeight,
      ite_eq_left ((definition514MarkedInitialLinksCoveredClass_mk _).mpr covered),
      definition514Equation561MarkedClassChoiceDecoder_mk]
    exact rowRead H
  · have each : ∀ H : {H : Finset ℕ // H ∈ (Quotient.out cls).1.labels.labelSet.powerset},
        ∀ᵐ z : Definition514RootLabelConfiguration d (Finset.Icc 1 s) ∂volume,
          markedClassWeight two hd positive tau fA cumulant
            (definition514MarkedExactFAtRootClass parameters ell (Finset.Icc 1 s)
              { molecule := Quotient.out cls, previousLabels := H.1,
                previousLabels_subset := Finset.mem_powerset.mp H.2 }) z = 0 := by
      intro H
      let marked : Definition514MarkedExactFAtRoot parameters ell (Finset.Icc 1 s) :=
        { molecule := Quotient.out cls, previousLabels := H.1,
          previousLabels_subset := Finset.mem_powerset.mp H.2 }
      by_cases covered : Definition514MarkedInitialLinksCovered marked
      · have absent : ¬ Nonempty (Anchor (definition511FClass parameters ell s
            (definition57ExactFAtRootIccEquiv parameters ell s marked.molecule))) := by
          have same : definition511FClass parameters ell s
              (definition57ExactFAtRootIccEquiv parameters ell s marked.molecule) = original :=
            congrArg (definition511FAtRootIccEquiv parameters ell s) (Quotient.out_eq cls)
          rw [same]
          exact present
        filter_upwards [ae_absent_marked_zero two hd positive tau fA cumulant marked covered absent]
          with z zero
        change markedClassWeight two hd positive tau fA cumulant
          (definition514MarkedExactFAtRootClass parameters ell (Finset.Icc 1 s) marked) z = 0
        rw [markedClassWeight,
          ite_eq_left ((definition514MarkedInitialLinksCoveredClass_mk marked).mpr covered),
          definition514Equation561MarkedClassChoiceDecoder_mk]
        exact zero
      · exact Filter.Eventually.of_forall fun z => by
          exact ite_eq_right covered
    have pulled := ((measurePreserving_paperConfigurationToConfiguration d s).symm
      (paperConfigurationMeasurableEquiv d s)).quasiMeasurePreserving.ae (ae_all_iff.mpr each)
    filter_upwards [pulled] with head zero
    rw [previous_sum_eq_tsum two hd positive tau fA cumulant]
    have selected : (anchorSection (parameters := parameters) (ell := ell) (s := s)).choose cls =
        Quotient.out cls := dite_eq_right present
    rw [selected, actualRegularClassMarkedProducts, dite_eq_right present]
    unfold representativePreviousSum
    symm
    calc
      _ = ∑' H : {H : Finset ℕ // H ∈ (Quotient.out cls).1.labels.labelSet.powerset},
          (0 : ℝ) := tsum_congr fun H => zero H
      _ = 0 := tsum_zero

/-- The original complete regular class products give the actual equation
(5.61) class sum. All original classes, markings, nonroot permutations and
factorials are retained; only proved unsupported zero branches disappear. -/
theorem ae_actualRegularClassMarkedProducts_sum_eq_nextLayer
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
    (factorL1 : Integrable fA)
    (previousL1 : ∀ previous, Integrable (cumulant.coherent.value previous)) :
    ∀ᵐ head : Configuration d s ∂volume,
      (∑' cls : Definition511F parameters ell s,
        actualRegularClassMarkedProducts two hd positive tau cls fA cumulant head) =
        ∑' H : {H : Finset ℕ // H ⊆ Finset.Icc 1 s},
          actualNextLayerRawCumulant parameters ell two hd positive tau fA cumulant H.1
              (fun label => (paperConfigurationMeasurableEquiv d s).symm head ⟨label.1, H.2 label.2⟩) *
            ∏ root : {root : ℕ // root ∈ Finset.Icc 1 s \ H.1},
              actualNextLayerFactor parameters ell two hd positive tau fA
                ((paperConfigurationMeasurableEquiv d s).symm head
                  ⟨root.1, (Finset.mem_sdiff.mp root.2).1⟩) := by
  letI : Finite (Definition511FAtRoot parameters ell (Finset.Icc 1 s)) := definition511FAtRoot_finite
  have each := ae_all_iff.mpr (fun cls : Definition511FAtRoot parameters ell (Finset.Icc 1 s) =>
    ae_original_class_eq_previous_sum two hd positive tau fA cumulant cls f0 finite factorL1 previousL1)
  filter_upwards [each] with head read
  calc
    _ = ∑' cls : Definition511FAtRoot parameters ell (Finset.Icc 1 s),
        actualRegularClassMarkedProducts two hd positive tau
          (definition511FAtRootIccEquiv parameters ell s cls) fA cumulant head :=
      ((definition511FAtRootIccEquiv parameters ell s).tsum_eq
        (fun cls => actualRegularClassMarkedProducts two hd positive tau cls fA cumulant head)).symm
    _ = _ := (tsum_congr read).trans
      (previous_sum_eq_nextLayer two hd positive tau fA cumulant anchorSection
        ((paperConfigurationMeasurableEquiv d s).symm head))

end OriginalClasses

end

end Boltzmann.HardSphere.Section5ActualAE.Topological
