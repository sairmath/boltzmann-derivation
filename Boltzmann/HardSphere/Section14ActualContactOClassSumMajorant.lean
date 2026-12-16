module

public import Boltzmann.HardSphere.Section14ActualContactOInsertionPreimage
public import Boltzmann.HardSphere.Section14ActualRootWholeQJointIso
public import Boltzmann.HardSphere.Proposition512Equation537Definition511TailFibers
public import Boltzmann.Molecule.ActualContactORegularExtensionMajorant
public import Boltzmann.Molecule.Definition73AllODeletionStateTransport
public import Boltzmann.Molecule.Remark513OrbitAverage
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Data.Fin.VecNotation

/-!
# The concrete qualified-contact class sum

The source carrier is the original Definition-5.11 one-root class and two
ordered original edges. Unsupported sources, repeated edges and empty
qualified-contact events contribute zero. A nonempty event itself produces
the actual well-formed O extension and its exact Definition-3.20 error class.
Its original physical root top end is the unique root top end of that
extension. The whole-Q forward majorant and genuine root-class transport
therefore compare the source contact weight to the original error-class mass.

The common nonnegative majorant is averaged over the original nonroot
permutations. Their actual cardinality cancels the printed q! denominator;
this asserts no invariance of a tensor, BODY mask or signed orbit term.
Reindexing only the root-class/ordered-edge-pair carrier uses the proved
creation preimage bound. Certificates, contact states and clocks are never
counted. All masses may be infinite.

This is a bound for the concrete contact sum. It supplies no ordered-contact,
AL-prime or residual coverage, and no logarithmic parameter estimate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section14ActualContactOClassSumMajorant

open Classical MeasureTheory Boltzmann.Molecule
open scoped BigOperators NNReal ENNReal

noncomputable section

private abbrev Pair (parameters : Definition57Parameters) (ell : ℕ) :=
  Section14ActualContactOInsertionPreimage.OriginalRootPair parameters ell

private abbrev original {parameters : Definition57Parameters} {ell : ℕ}
    (pair : Pair parameters ell) : LabeledMolecule := (Quotient.out pair.1).1

private def pairEdges {parameters : Definition57Parameters} {ell : ℕ}
    (pair : Pair parameters ell) : Fin 2 → (original pair).data.incidence.Edge :=
  ![pair.2.1, pair.2.2]

private theorem originalRoot {parameters : Definition57Parameters} {ell : ℕ}
    (pair : Pair parameters ell) : MoleculeData.HasUniqueRootLabeledOne (original pair) :=
  (definition57RootLabelsAreInitialSegment_one_iff _).mp (Quotient.out pair.1).2.1.2.2.1

private def root {parameters : Definition57Parameters} {ell : ℕ}
    (pair : Pair parameters ell) : RootLine (original pair).data.layers :=
  ⟨(original pair).section14RootLine (originalRoot pair),
    (original pair).section14RootLine_isRoot (originalRoot pair)⟩

private abbrev supported {parameters : Definition57Parameters} {ell : ℕ}
    (pair : Pair parameters ell) : Prop :=
  (original pair).data.IsFull ∧ (original pair).data.incidence.linkCount = 0

private def contactEvent {parameters : Definition57Parameters} {ell : ℕ}
    (pair : Pair parameters ell) {d : ℕ} (epsilon : ℝ) (tau : PositiveLayerWidth)
    (test : Set (PhasePoint d)) :=
  ActualContactORegularExtensionMajorant.qualifiedContactRootEvent
    (original pair).data (pairEdges pair) (original pair).wellFormed epsilon tau (root pair) test

private def contactWeight {parameters : Definition57Parameters} {ell : ℕ}
    (pair : Pair parameters ell) {d : ℕ} (epsilon : ℝ) (tau : PositiveLayerWidth)
    (g : PhasePoint d → ℝ) (test : Set (PhasePoint d)) : ℝ≥0∞ :=
  if supported pair then
    if pair.2.1 ≠ pair.2.2 then
      ENNReal.ofReal (associatedIntegralEpsilonFactor d (original pair).data epsilon) *
        ∫⁻ state in contactEvent pair epsilon tau test,
          ENNReal.ofReal |(original pair).data.section14InputQ tau g state|
          ∂((original pair).wellFormed.parentAcyclic.definition73AtomLinearization).definition73ScheduledRegularJointMeasure
              (original pair).wellFormed.definition73AtomBranchPresentationFamily epsilon
    else 0
  else 0

private abbrev livePredicate {parameters : Definition57Parameters} {ell : ℕ}
    (pair : Pair parameters ell) {d : ℕ} (epsilon : ℝ) (tau : PositiveLayerWidth)
    (test : Set (PhasePoint d)) : Prop :=
  supported pair ∧ pair.2.1 ≠ pair.2.2 ∧ (contactEvent pair epsilon tau test).Nonempty

private abbrev Live (parameters : Definition57Parameters) (ell : ℕ) {d : ℕ}
    (epsilon : ℝ) (tau : PositiveLayerWidth) (test : Set (PhasePoint d)) :=
  {pair : Pair parameters ell // livePredicate pair epsilon tau test}

private instance {parameters : Definition57Parameters} {ell : ℕ} :
    Finite (Pair parameters ell) := by
  letI : Finite (Definition511T parameters ell) := definition511F_finite
  infer_instance

private theorem contactWeight_zero_of_not_live
    {parameters : Definition57Parameters} {ell : ℕ} (pair : Pair parameters ell)
    {d : ℕ} (epsilon : ℝ) (tau : PositiveLayerWidth) (g : PhasePoint d → ℝ)
    (test : Set (PhasePoint d)) (notLive : ¬ livePredicate pair epsilon tau test) :
    contactWeight pair epsilon tau g test = 0 := by
  by_cases support : supported pair
  · by_cases different : pair.2.1 ≠ pair.2.2
    · have empty : contactEvent pair epsilon tau test = ∅ := by
        apply Set.not_nonempty_iff_eq_empty.mp
        exact fun nonempty => notLive ⟨support, different, nonempty⟩
      simp only [contactWeight, ite_eq_left support, ite_eq_left different, empty,
        Measure.restrict_empty, lintegral_zero_measure, mul_zero]
    · simp only [contactWeight, ite_eq_left support, ite_eq_right different]
  · simp only [contactWeight, ite_eq_right support]

private theorem contactWeight_tsum_live
    {parameters : Definition57Parameters} {ell : ℕ} {d : ℕ}
    (epsilon : ℝ) (tau : PositiveLayerWidth) (g : PhasePoint d → ℝ)
    (test : Set (PhasePoint d)) :
    (∑' pair : Pair parameters ell, contactWeight pair epsilon tau g test) =
      ∑' pair : Live parameters ell epsilon tau test, contactWeight pair.1 epsilon tau g test := by
  symm
  apply tsum_subtype_eq_of_support_subset
    (f := fun pair : Pair parameters ell => contactWeight pair epsilon tau g test)
    (s := {pair : Pair parameters ell | livePredicate pair epsilon tau test})
  intro pair nonzero
  by_contra notLive
  exact nonzero (contactWeight_zero_of_not_live pair epsilon tau g test notLive)

private theorem originalIsT
    {parameters : Definition57Parameters} {ell : ℕ}
    {earlier : MoleculeData.Definition320TParameters}
    (agreement : Definition57320ExactTParameterAgreement parameters ell earlier)
    (pair : Pair parameters ell) (support : supported pair) :
    MoleculeData.ExactIsTRepresentative earlier (original pair) :=
  (definition57ExactIsFRepresentative_one_and_noInitialLinks_iff_exactIsTRepresentative
    parameters ell earlier agreement _).mp ⟨(Quotient.out pair.1).2, support.2⟩

private theorem originalSingleLayer {parameters : Definition57Parameters} {ell : ℕ}
    (pair : Pair parameters ell) :
    (original pair).data.layers.bounds.ellLo = (original pair).data.layers.bounds.ellHi :=
  (Quotient.out pair.1).2.1.2.1.1.trans (Quotient.out pair.1).2.1.2.1.2.symm

private structure ContactWitness {parameters : Definition57Parameters} {ell : ℕ}
    (pair : Pair parameters ell) {d : ℕ} (epsilon : ℝ) (tau : PositiveLayerWidth) where
  state : Definition73AllEdgeRealAssociatedVariables d (original pair).data.incidence
  domain : state.2 ∈ definition73RealAssociatedTimeDomain (original pair).data.layers tau
  query : ℝ≥0
  qualified : ActualContactORegularExtensionMajorant.qualifiedContactAt
    (original pair).data (pairEdges pair) epsilon tau state query

private theorem contactWitness_nonempty
    {parameters : Definition57Parameters} {ell : ℕ} {d : ℕ}
    {epsilon : ℝ} {tau : PositiveLayerWidth} {test : Set (PhasePoint d)}
    (pair : Live parameters ell epsilon tau test) :
    Nonempty (ContactWitness pair.1 (d := d) epsilon tau) := by
  obtain ⟨state, domain, _rootTest, query, qualified⟩ := pair.2.2.2
  exact ⟨⟨state, domain, query, qualified⟩⟩

private def witness {parameters : Definition57Parameters} {ell : ℕ} {d : ℕ}
    {epsilon : ℝ} {tau : PositiveLayerWidth} {test : Set (PhasePoint d)}
    (pair : Live parameters ell epsilon tau test) : ContactWitness pair.1 (d := d) epsilon tau :=
  Classical.choice (contactWitness_nonempty pair)

private theorem edgesDifferent {parameters : Definition57Parameters} {ell : ℕ} {d : ℕ}
    {epsilon : ℝ} {tau : PositiveLayerWidth} {test : Set (PhasePoint d)}
    (pair : Live parameters ell epsilon tau test) : pairEdges pair.1 0 ≠ pairEdges pair.1 1 :=
  pair.2.2.1

private def expanded {parameters : Definition57Parameters} {ell : ℕ} {d : ℕ}
    {epsilon : ℝ} {tau : PositiveLayerWidth} {test : Set (PhasePoint d)}
    (pair : Live parameters ell epsilon tau test) : LabeledMolecule :=
  ActualContactOInsertion.labeledTarget (original pair.1).data (pairEdges pair.1)
    (original pair.1).wellFormed pair.2.1.2 (originalSingleLayer pair.1) (edgesDifferent pair)
    (witness pair).state.2 (witness pair).query (witness pair).domain.2
    (witness pair).qualified.2.1 (witness pair).qualified.2.2.1 (original pair.1).labels

private def created {parameters : Definition57Parameters} {ell : ℕ} {d : ℕ}
    {epsilon : ℝ} {tau : PositiveLayerWidth} {test : Set (PhasePoint d)}
    (pair : Live parameters ell epsilon tau test) :
    LabeledOCreation (original pair.1) (expanded pair) :=
  ActualContactOInsertion.labeledCreation (original pair.1).data (pairEdges pair.1)
    (original pair.1).wellFormed pair.2.1.1 pair.2.1.2 (originalSingleLayer pair.1)
    (edgesDifferent pair) (witness pair).state.2 (witness pair).query (witness pair).domain.2
    (witness pair).qualified.2.1 (witness pair).qualified.2.2.1 (original pair.1).labels

private def generation
    {parameters : Definition57Parameters} {ell : ℕ}
    {earlier : MoleculeData.Definition320TParameters}
    (agreement : Definition57320ExactTParameterAgreement parameters ell earlier)
    {d : ℕ} {epsilon : ℝ} {tau : PositiveLayerWidth} {test : Set (PhasePoint d)}
    (pair : Live parameters ell epsilon tau test) :
    ExactDefinition320TErrorGeneration earlier (expanded pair) :=
  ⟨original pair.1, originalIsT agreement pair.1 pair.2.1, created pair⟩

private def errorImage
    {parameters : Definition57Parameters} {ell : ℕ}
    {earlier : MoleculeData.Definition320TParameters}
    (agreement : Definition57320ExactTParameterAgreement parameters ell earlier)
    {d : ℕ} {epsilon : ℝ} {tau : PositiveLayerWidth} {test : Set (PhasePoint d)}
    (pair : Live parameters ell epsilon tau test) : ExactDefinition320TError earlier :=
  ExactDefinition320TError.mk (generation agreement pair)

private theorem deletion_topEnd {source target : MoleculeData}
    (deletion : ODeletion source target) (line : source.incidence.Line) :
    deletion.topEndEquiv (deletion.sourceWellFormed.lineEndWellFormed.topEndOf line) =
      deletion.targetWellFormed.lineEndWellFormed.topEndOf (deletion.lineEquiv line) := by
  have top := deletion.targetWellFormed.lineEndWellFormed.topEndOf_lineOfEdge
    (deletion.topEndEquiv (deletion.sourceWellFormed.lineEndWellFormed.topEndOf line))
  rw [deletion.topEndEquiv_edge, deletion.lineOfEdge_map,
    deletion.sourceWellFormed.lineEndWellFormed.lineOfEdge_topEndOf] at top
  exact top.symm

private theorem expanded_topEnd
    {parameters : Definition57Parameters} {ell : ℕ}
    {earlier : MoleculeData.Definition320TParameters}
    (agreement : Definition57320ExactTParameterAgreement parameters ell earlier)
    {d : ℕ} {epsilon : ℝ} {tau : PositiveLayerWidth} {test : Set (PhasePoint d)}
    (pair : Live parameters ell epsilon tau test) :
    (expanded pair).wellFormed.lineEndWellFormed.topEndOf
        ((expanded pair).section14RootLine (generation agreement pair).section14_unique_root) =
      ActualContactOInsertion.topEndEquiv (original pair.1).data (pairEdges pair.1)
        (original pair.1).wellFormed.linePathWellFormed (edgesDifferent pair)
        ((original pair.1).wellFormed.lineEndWellFormed.topEndOf (root pair.1).1) := by
  let c := (created pair).creation
  let newRoot := (expanded pair).section14RootLine (generation agreement pair).section14_unique_root
  have mappedRoot : c.lineEquiv newRoot = (root pair.1).1 :=
    (originalRoot pair.1).1.unique
      ((c.isRootLine_iff newRoot).mp ((expanded pair).section14RootLine_isRoot
        (generation agreement pair).section14_unique_root)) (root pair.1).2
  have read := deletion_topEnd c newRoot
  rw [mappedRoot] at read
  let top := ActualContactOInsertion.topEndEquiv (original pair.1).data (pairEdges pair.1)
    (original pair.1).wellFormed.linePathWellFormed (edgesDifferent pair)
  have creationTop : c.topEndEquiv = top.symm := rfl
  rw [creationTop] at read
  apply top.symm.injective
  change top.symm ((expanded pair).wellFormed.lineEndWellFormed.topEndOf newRoot) =
    top.symm (top ((original pair.1).wellFormed.lineEndWellFormed.topEndOf (root pair.1).1))
  rw [Equiv.symm_apply_apply]
  exact read

private theorem expanded_mass_majorant
    {parameters : Definition57Parameters} {ell : ℕ}
    {earlier : MoleculeData.Definition320TParameters}
    (agreement : Definition57320ExactTParameterAgreement parameters ell earlier)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    {tau : PositiveLayerWidth} (g : PhasePoint d → ℝ) (measurableG : Measurable g)
    {test : Set (PhasePoint d)} (measurableTest : MeasurableSet test)
    (pair : Live parameters ell epsilon tau test) :
    contactWeight pair.1 epsilon tau g test ≤
      Section14ActualRootWholeQJointIso.rootWholeQJointMass
        (expanded pair).data (expanded pair).wellFormed
        (expanded pair).wellFormed.parentAcyclic.definition73AtomLinearization
        (expanded pair).wellFormed.definition73AtomBranchPresentationFamily epsilon tau g
        ⟨(expanded pair).section14RootLine (generation agreement pair).section14_unique_root,
          (expanded pair).section14RootLine_isRoot (generation agreement pair).section14_unique_root⟩ test := by
  have bound := ActualContactORegularExtensionMajorant.wholeQ_scheduledRegularJoint_majorant
    (original pair.1).data (pairEdges pair.1) (original pair.1).wellFormed pair.2.1.1
    pair.2.1.2 (originalSingleLayer pair.1) (edgesDifferent pair)
    (original pair.1).wellFormed.parentAcyclic.definition73AtomLinearization
    (expanded pair).wellFormed.parentAcyclic.definition73AtomLinearization
    (original pair.1).wellFormed.definition73AtomBranchPresentationFamily
    (expanded pair).wellFormed.definition73AtomBranchPresentationFamily hd epsilon positive tau
    (root pair.1) test measurableTest g measurableG
  have top := congrArg Subtype.val (expanded_topEnd agreement pair)
  simp only [contactWeight, ite_eq_left pair.2.1, ite_eq_left pair.2.2.1]
  change ENNReal.ofReal (associatedIntegralEpsilonFactor d (original pair.1).data epsilon) *
      (∫⁻ state in contactEvent pair.1 epsilon tau test,
        ENNReal.ofReal |(original pair.1).data.section14InputQ tau g state|
        ∂((original pair.1).wellFormed.parentAcyclic.definition73AtomLinearization).definition73ScheduledRegularJointMeasure
            (original pair.1).wellFormed.definition73AtomBranchPresentationFamily epsilon) ≤
      ENNReal.ofReal (associatedIntegralEpsilonFactor d (expanded pair).data epsilon) *
        ∫⁻ state in
          {state : Definition73AllEdgeRealAssociatedVariables d (expanded pair).data.incidence |
            state.2 ∈ definition73RealAssociatedTimeDomain (expanded pair).data.layers tau ∧
            Kinetic.freeTransport ((((original pair.1).data.layers.bounds.top).1 : ℝ) * (tau.1 : ℝ))
              (state.1 ((expanded pair).wellFormed.lineEndWellFormed.topEndOf
                ((expanded pair).section14RootLine
                  (generation agreement pair).section14_unique_root)).1) ∈ test},
          ENNReal.ofReal |(expanded pair).data.section14InputQ tau g state|
          ∂((expanded pair).wellFormed.parentAcyclic.definition73AtomLinearization).definition73ScheduledRegularJointMeasure
              (expanded pair).wellFormed.definition73AtomBranchPresentationFamily epsilon
  simp only [top]
  exact bound

private theorem errorRoot {earlier : MoleculeData.Definition320TParameters}
    (errorClass : ExactDefinition320TError earlier) :
    MoleculeData.HasUniqueRootLabeledOne (Quotient.out errorClass).1 :=
  (Classical.choice (Quotient.out errorClass).2).section14_unique_root

private def errorMass {earlier : MoleculeData.Definition320TParameters}
    (errorClass : ExactDefinition320TError earlier) {d : ℕ}
    (epsilon : ℝ) (tau : PositiveLayerWidth) (g : PhasePoint d → ℝ)
    (test : Set (PhasePoint d)) : ℝ≥0∞ :=
  Section14ActualRootWholeQJointIso.rootWholeQJointMass
    (Quotient.out errorClass).1.data (Quotient.out errorClass).1.wellFormed
    (Quotient.out errorClass).1.wellFormed.parentAcyclic.definition73AtomLinearization
    (Quotient.out errorClass).1.wellFormed.definition73AtomBranchPresentationFamily epsilon tau g
    ⟨(Quotient.out errorClass).1.section14RootLine (errorRoot errorClass),
      (Quotient.out errorClass).1.section14RootLine_isRoot (errorRoot errorClass)⟩ test

private theorem contactWeight_le_errorMass
    {parameters : Definition57Parameters} {ell : ℕ}
    {earlier : MoleculeData.Definition320TParameters}
    (agreement : Definition57320ExactTParameterAgreement parameters ell earlier)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    {tau : PositiveLayerWidth} (g : PhasePoint d → ℝ) (measurableG : Measurable g)
    {test : Set (PhasePoint d)} (measurableTest : MeasurableSet test)
    (pair : Live parameters ell epsilon tau test) :
    contactWeight pair.1 epsilon tau g test ≤ errorMass (errorImage agreement pair) epsilon tau g test := by
  have representatives :
      Quotient.mk (representativeSetoid (MoleculeData.ExactIsTErrorRepresentative earlier))
          ⟨expanded pair, ⟨generation agreement pair⟩⟩ =
        Quotient.mk _ (Quotient.out (errorImage agreement pair)) :=
    (Quotient.out_eq (errorImage agreement pair)).symm
  obtain ⟨iso⟩ := (Quotient.exact representatives :
    LabeledMoleculeEquivalent (expanded pair) (Quotient.out (errorImage agreement pair)).1)
  have sameMass := Section14ActualRootWholeQJointIso.rootWholeQJointMass_uniqueRoot_iso
    iso (generation agreement pair).section14_unique_root (errorRoot (errorImage agreement pair))
    (expanded pair).wellFormed.parentAcyclic.definition73AtomLinearization
    (Quotient.out (errorImage agreement pair)).1.wellFormed.parentAcyclic.definition73AtomLinearization
    (expanded pair).wellFormed.definition73AtomBranchPresentationFamily
    (Quotient.out (errorImage agreement pair)).1.wellFormed.definition73AtomBranchPresentationFamily
    epsilon tau g measurableG test measurableTest
  exact (expanded_mass_majorant agreement hd positive g measurableG measurableTest pair).trans_eq sameMass

private theorem image_creates
    {parameters : Definition57Parameters} {ell : ℕ}
    {earlier : MoleculeData.Definition320TParameters}
    (agreement : Definition57320ExactTParameterAgreement parameters ell earlier)
    {d : ℕ} {epsilon : ℝ} {tau : PositiveLayerWidth} {test : Set (PhasePoint d)}
    (pair : Live parameters ell epsilon tau test) :
    Section14ActualContactOInsertionPreimage.OriginalRootPairCreates
      agreement (errorImage agreement pair) pair.1 :=
  ⟨pair.2.1, expanded pair, created pair, rfl, rfl, rfl⟩

private theorem imageFiber_card_le
    {parameters : Definition57Parameters} {ell : ℕ}
    {earlier : MoleculeData.Definition320TParameters}
    (agreement : Definition57320ExactTParameterAgreement parameters ell earlier)
    {d : ℕ} (epsilon : ℝ) (tau : PositiveLayerWidth) (test : Set (PhasePoint d))
    (errorClass : ExactDefinition320TError earlier) :
    Nat.card {pair : Live parameters ell epsilon tau test // errorImage agreement pair = errorClass} ≤
      2 * (earlier.exactTAtomBound + 1) := by
  let forget : {pair : Live parameters ell epsilon tau test // errorImage agreement pair = errorClass} →
      {pair : Pair parameters ell //
        Section14ActualContactOInsertionPreimage.OriginalRootPairCreates agreement errorClass pair} :=
    fun pair => ⟨pair.1.1, by
      have produced := image_creates agreement pair.1
      rw [pair.2] at produced
      exact produced⟩
  have injective : Function.Injective forget := by
    intro first second same
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg
      (fun value : {pair : Pair parameters ell //
        Section14ActualContactOInsertionPreimage.OriginalRootPairCreates agreement errorClass pair} =>
        value.1) same
  exact (Nat.card_le_card_of_injective forget injective).trans
    (Section14ActualContactOInsertionPreimage.originalRootPairFiber_card_le_caps agreement errorClass)

private theorem contact_pair_sum_majorant
    {parameters : Definition57Parameters} {ell : ℕ}
    {earlier : MoleculeData.Definition320TParameters}
    (agreement : Definition57320ExactTParameterAgreement parameters ell earlier)
    {d : ℕ} (hd : 2 ≤ d) (epsilon : ℝ) (positive : 0 < epsilon)
    (tau : PositiveLayerWidth) (g : PhasePoint d → ℝ) (measurableG : Measurable g)
    (test : Set (PhasePoint d)) (measurableTest : MeasurableSet test) :
    (∑' pair : Pair parameters ell, contactWeight pair epsilon tau g test) ≤
      (2 * (earlier.exactTAtomBound + 1) : ℝ≥0∞) *
        ∑' errorClass : ExactDefinition320TError earlier, errorMass errorClass epsilon tau g test := by
  rw [contactWeight_tsum_live]
  calc
    _ ≤ ∑' pair : Live parameters ell epsilon tau test,
        errorMass (errorImage agreement pair) epsilon tau g test :=
      ENNReal.tsum_le_tsum (contactWeight_le_errorMass agreement hd positive g measurableG measurableTest)
    _ = ∑' errorClass : ExactDefinition320TError earlier,
        ∑' pair : {pair : Live parameters ell epsilon tau test // errorImage agreement pair = errorClass},
          errorMass (errorImage agreement pair.1) epsilon tau g test :=
      (ENNReal.tsum_fiberwise (fun pair => errorMass (errorImage agreement pair) epsilon tau g test)
        (errorImage agreement)).symm
    _ ≤ ∑' errorClass : ExactDefinition320TError earlier,
        (2 * (earlier.exactTAtomBound + 1) : ℝ≥0∞) * errorMass errorClass epsilon tau g test := by
      apply ENNReal.tsum_le_tsum
      intro errorClass
      letI := Fintype.ofFinite
        {pair : Live parameters ell epsilon tau test // errorImage agreement pair = errorClass}
      have constant :
          (∑' pair : {pair : Live parameters ell epsilon tau test // errorImage agreement pair = errorClass},
            errorMass (errorImage agreement pair.1) epsilon tau g test) =
          (Nat.card {pair : Live parameters ell epsilon tau test // errorImage agreement pair = errorClass} : ℝ≥0∞) *
            errorMass errorClass epsilon tau g test := by
        calc
          _ = ∑' _ : {pair : Live parameters ell epsilon tau test // errorImage agreement pair = errorClass},
              errorMass errorClass epsilon tau g test := tsum_congr fun pair => by rw [pair.2]
          _ = _ := by
            simp only [tsum_fintype, Finset.sum_const, Finset.card_univ,
              nsmul_eq_mul, Nat.card_eq_fintype_card]
      rw [constant]
      have coefficient :
          (Nat.card {pair : Live parameters ell epsilon tau test // errorImage agreement pair = errorClass} : ℝ≥0∞) ≤
            (2 * (earlier.exactTAtomBound + 1) : ℝ≥0∞) := by
        exact_mod_cast imageFiber_card_le agreement epsilon tau test errorClass
      exact mul_le_mul_left coefficient _
    _ = _ := ENNReal.tsum_mul_left

private theorem original_nonroot_count {parameters : Definition57Parameters} {ell : ℕ}
    (cls : Definition511T parameters ell) :
    (Quotient.out cls).1.data.layers.nonrootLineNumber =
      definition537Definition511FParticleCount cls - 1 := by
  have count : definition537Definition511FParticleCount cls =
      (Quotient.out cls).1.data.incidence.particleLineNumber := by
    calc
      _ = definition537Definition511FParticleCount
          (definition511FClass parameters ell 1 (Quotient.out cls)) :=
        congrArg definition537Definition511FParticleCount (Quotient.out_eq cls).symm
      _ = _ := definition537Definition511FParticleCount_mk _
  rw [count]
  exact nonrootLineNumber_eq_particleLineNumber_sub_of_rootLabelSet_eq_Icc
    (Quotient.out cls).1 1 (Quotient.out cls).2.1.2.2.1

/-- The concrete common qualified-contact majorant, averaged over the
original nonroot permutations with the literal printed q! denominator.
The inner weight retains the original whole Q, whole D, physical root and
one epsilon factor; unsupported, repeated and empty contacts give zero. -/
def contactOrbitPairSum (parameters : Definition57Parameters) (ell : ℕ) {d : ℕ}
    (epsilon : ℝ) (tau : PositiveLayerWidth) (g : PhasePoint d → ℝ)
    (test : Set (PhasePoint d)) : ℝ≥0∞ :=
  ∑' cls : Definition511T parameters ell,
    (∑ _ : NonrootLinePermutation (Quotient.out cls).1,
      ∑' edges : (Quotient.out cls).1.data.incidence.Edge × (Quotient.out cls).1.data.incidence.Edge,
        contactWeight ⟨cls, edges⟩ epsilon tau g test) /
      ((definition537Definition511FParticleCount cls - 1).factorial : ℝ≥0∞)

/-- The original exact Definition-3.20 error-class whole-Q root-tested
joint mass sum, with one epsilon factor in each row, allowing infinity. -/
def errorWholeQClassSum (earlier : MoleculeData.Definition320TParameters) {d : ℕ}
    (epsilon : ℝ) (tau : PositiveLayerWidth) (g : PhasePoint d → ℝ)
    (test : Set (PhasePoint d)) : ℝ≥0∞ :=
  ∑' errorClass : ExactDefinition320TError earlier, errorMass errorClass epsilon tau g test

private theorem contactOrbitPairSum_eq_pair_sum
    (parameters : Definition57Parameters) (ell : ℕ) {d : ℕ}
    (epsilon : ℝ) (tau : PositiveLayerWidth) (g : PhasePoint d → ℝ)
    (test : Set (PhasePoint d)) :
    contactOrbitPairSum parameters ell epsilon tau g test =
      ∑' pair : Pair parameters ell, contactWeight pair epsilon tau g test := by
  unfold contactOrbitPairSum
  rw [ENNReal.tsum_sigma']
  apply tsum_congr
  intro cls
  rw [Finset.sum_const, Finset.card_univ, NonrootLinePermutation.card,
    original_nonroot_count, nsmul_eq_mul, mul_comm]
  exact ENNReal.mul_div_cancel_right
    (by exact_mod_cast Nat.factorial_ne_zero (definition537Definition511FParticleCount cls - 1))
    (ENNReal.natCast_ne_top _)

/-- Forward insertion, original q! cancellation and the actual root-pair
preimage count bound the concrete contact sum by the original error-class
sum. No coverage, target equality, summability or supplied fiber bound is
a premise; the entire input and original physical root are retained. -/
theorem contactOrbitPairSum_le_errorWholeQClassSum
    {parameters : Definition57Parameters} {ell : ℕ}
    {earlier : MoleculeData.Definition320TParameters}
    (agreement : Definition57320ExactTParameterAgreement parameters ell earlier)
    {d : ℕ} (hd : 2 ≤ d) (epsilon : ℝ) (positive : 0 < epsilon)
    (tau : PositiveLayerWidth) (g : PhasePoint d → ℝ) (measurableG : Measurable g)
    (test : Set (PhasePoint d)) (measurableTest : MeasurableSet test) :
    contactOrbitPairSum parameters ell epsilon tau g test ≤
      (2 * (earlier.exactTAtomBound + 1) : ℝ≥0∞) *
        errorWholeQClassSum earlier epsilon tau g test := by
  rw [contactOrbitPairSum_eq_pair_sum]
  exact contact_pair_sum_majorant agreement hd epsilon positive tau g measurableG test measurableTest

end

end Boltzmann.HardSphere.Section14ActualContactOClassSumMajorant
