module

public import Boltzmann.Main.Section14ActualMixedAbsoluteJointBound
public import Boltzmann.Main.Section14ActualLeadingFullSourceBridge
public import Boltzmann.Main.Section14ActualFullSourceSignedClassResidualJointReadback
public import Mathlib.MeasureTheory.Function.AEEqOfIntegral
public import Mathlib.Probability.Kernel.MeasurableIntegral

/-!
# A measurable conditional source for the complete actual native step

The original complete signed mask includes BODY, ordered contact and AL-prime,
and its O sign occurs once. Its joint signed density is integrable but need not
be Borel measurable. We take the measurable outer hull of its nonzero support
under the same original scheduled joint measure. The resulting signed density
retains the literal whole input Q and is equal to the original density almost
everywhere. On every state it vanishes when Q vanishes, is dominated by |Q|,
and can only decrease the difference from the original signed regular input.

The conditional kernel is the constructed fixed-top kernel of the genuine
root boundary of the full source. Original full sources themselves have no
fixed top end. The physical root chart, whole joint measure, all bottom inputs,
each original permutation, factorial and outside epsilon factor are retained.
Kernel integration provides an everywhere defined measurable marginal. L1 and
readback use the true whole-joint law, not an ambient assertion restricted to a
fixed fiber. No every-root contact cover or numerical Bol bound is claimed.

Consumer: the complete measurable native recursion and its future own-root
leading and subleading estimates. This file first supplies positive-atom sources;
it does not identify the empty-atom backward kernel with an empty index block.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Main.Section14ActualCompletePointwiseNativeStep

open Classical MeasureTheory ProbabilityTheory Boltzmann.Molecule Boltzmann.HardSphere
open Section5ActualAE.Topological Section14ActualSingleOOrbit
open Section14ActualMixedMaskedJointReadback Section14ActualMixedAbsoluteJointBound
open Section14ActualLeadingFullSourceBridge Section14ActualInputIntegrability
open Boltzmann.Estimates.Section14ActualFNativePaperStep
open RetainedFixedTopDisintegration MixedFixedRootCompositionTopFixed
open scoped BigOperators ProbabilityTheory ENNReal NNReal

noncomputable section

private theorem product_zero_or_one {I : Type*} (s : Finset I) (f : I → ℝ)
    (binary : ∀ i ∈ s, f i = 0 ∨ f i = 1) :
    (∏ i ∈ s, f i) = 0 ∨ (∏ i ∈ s, f i) = 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact Or.inr (by simp)
  | @insert i s absent ih =>
    rw [Finset.prod_insert absent]
    rcases binary i (Finset.mem_insert_self i s) with zero | one
    · exact Or.inl (by rw [zero, zero_mul])
    · rw [one, one_mul]
      exact ih (fun j member => binary j (Finset.mem_insert_of_mem member))

private theorem binary_mul {first second : ℝ}
    (hf : first = 0 ∨ first = 1) (hs : second = 0 ∨ second = 1) :
    first * second = 0 ∨ first * second = 1 := by
  rcases hf with rfl | rfl <;> rcases hs with rfl | rfl <;> norm_num

private theorem marked_component_weight_binary
    {N layer s : ℕ} {parameters : Definition57Parameters} {fits : s ≤ N}
    (split : Definition510Equation525526PhysicalSplitBoundary N layer s parameters fits)
    (small : (definition510RootedTruncatedPenroseData (retainedBaseOriginal split) fits).AllRootComponentsSmall
      parameters.Lambda split.source.2.1.1)
    (previous : Finset ℕ)
    (roots : Definition510Equation525PhysicalSourceHasPaperRoots split.source)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (tau : PositiveLayerWidth)
    (part : Option (Definition514SingleRoot
      ((canonicalSourceSplit split).retainedOwnerMolecule small) previous))
    (initial : Definition51FullConfiguration d N) :
    markedActualComponentLocalWeight split small previous roots hd positive tau part initial = 0 ∨
      markedActualComponentLocalWeight split small previous roots hd positive tau part initial =
        overlapAtomSign (definition514ActualComponentOneLayerMolecule
          ((canonicalSourceSplit split).retainedOwnerMolecule small) previous part).molecule.data := by
  let localM := definition514ActualComponentOneLayerMolecule
    ((canonicalSourceSplit split).retainedOwnerMolecule small) previous part
  let boundary := definition57ExactCanonicalCarrierBoundary_of_labels localM
    (markedActualDeletion split small previous roots part)
    (markedActualComponentBounds split small previous roots part) localM.molecule.labels.injective
  let indexing := definition57ExactPaperOAtomIndexing_of_forest localM
    ((definition514ActualComponentRestriction
      ((canonicalSourceSplit split).retainedOwnerMolecule small) previous part).deletedClusterGraph_isForest_of_source
        ((canonicalSourceSplit split).retainedOwnerMolecule small).2.1.2.2.2.2.2)
  have body : clusterSupportIndicator
      (definition514ActualComponentOneLayerMolecule
        ((canonicalSourceSplit split).retainedOwnerMolecule small) previous part)
      boundary
      hd positive parameters.Lambda parameters.Gamma tau.1 initial = 0 ∨
      clusterSupportIndicator
        (definition514ActualComponentOneLayerMolecule
          ((canonicalSourceSplit split).retainedOwnerMolecule small) previous part)
        boundary
        hd positive parameters.Lambda parameters.Gamma tau.1 initial = 1 := by
    unfold clusterSupportIndicator
    apply product_zero_or_one
    intro cluster _
    split_ifs <;> norm_num
  have ordered : definition57PropositionIndicator
      (paperOrderedContactEvent
        (definition514ActualComponentOneLayerMolecule
          ((canonicalSourceSplit split).retainedOwnerMolecule small) previous part)
        boundary
        hd positive parameters.Lambda parameters.Gamma tau.1
        indexing initial) = 0 ∨
      definition57PropositionIndicator
        (paperOrderedContactEvent
          (definition514ActualComponentOneLayerMolecule
            ((canonicalSourceSplit split).retainedOwnerMolecule small) previous part)
          boundary
          hd positive parameters.Lambda parameters.Gamma tau.1
          indexing initial) = 1 := by
    unfold definition57PropositionIndicator
    split_ifs <;> norm_num
  have allowed : markedActualAllowedMultiplier (canonicalSourceSplit split) small previous
      hd positive tau.1 initial part = 0 ∨
      markedActualAllowedMultiplier (canonicalSourceSplit split) small previous
        hd positive tau.1 initial part = 1 := by
    unfold markedActualAllowedMultiplier
    apply product_zero_or_one
    intro overlap _
    unfold restrictedCBaseNoninteractionFactor definition57PropositionIndicator
    split_ifs <;> norm_num
  unfold markedActualComponentLocalWeight
  rcases binary_mul (binary_mul body ordered) allowed with zero | one
  · left
    rw [mul_assoc, zero, mul_zero]
  · right
    rw [mul_assoc, one, mul_one]

private theorem marked_native_weight_binary
    {N layer s : ℕ} {parameters : Definition57Parameters} {fits : s ≤ N}
    (split : Definition510Equation525526PhysicalSplitBoundary N layer s parameters fits)
    (small : (definition510RootedTruncatedPenroseData (retainedBaseOriginal split) fits).AllRootComponentsSmall
      parameters.Lambda split.source.2.1.1)
    (previous : Finset ℕ)
    (roots : Definition510Equation525PhysicalSourceHasPaperRoots split.source)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (tau : PositiveLayerWidth)
    (part : Option (Definition514SingleRoot
      ((canonicalSourceSplit split).retainedOwnerMolecule small) previous))
    (initial : Configuration d
      (definition514ActualComponentOneLayerMolecule
        ((canonicalSourceSplit split).retainedOwnerMolecule small) previous part).molecule.data.incidence.lineCount) :
    markedActualNativeLocalWeight split small previous roots hd positive tau part initial = 0 ∨
      markedActualNativeLocalWeight split small previous roots hd positive tau part initial =
        overlapAtomSign (definition514ActualComponentOneLayerMolecule
          ((canonicalSourceSplit split).retainedOwnerMolecule small) previous part).molecule.data := by
  unfold markedActualNativeLocalWeight
  exact marked_component_weight_binary split small previous roots hd positive tau part _

private def allMarked {parameters : Definition57Parameters} {ell : ℕ}
    (M : Definition57ExactF parameters ell 1) :
    Definition514MarkedExactFAtRoot parameters ell (Finset.Icc 1 1) where
  molecule := ⟨M.1,
    (definition57ExactIsFRepresentativeAtRoot_Icc_iff parameters ell 1 M.1).mpr M.2⟩
  previousLabels := M.1.labels.labelSet
  previousLabels_subset := Finset.Subset.refl _

variable {parameters : Definition57Parameters} {ell : ℕ}
  (M : Definition57ExactF parameters ell 1) (two : 2 ≤ parameters.Lambda)
  (supported : M.1.data.IsFull ∧ M.1.data.incidence.linkCount = 0)
  (permutation : NonrootLinePermutation
    (definition514QNormalizedMarkedExactFAtRoot (allMarked M)).molecule.1)

private theorem mask_binary {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ}
    (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (state : Definition73AllEdgeRealAssociatedVariables d M.1.data.incidence) :
    actualMixedOrbitMask M two supported permutation hd positive tau state = 0 ∨
      actualMixedOrbitMask M two supported permutation hd positive tau state = overlapAtomSign M.1.data := by
  let p := actualSingleOOrbitPresentation M two supported permutation
  let split := actualRealizedPairSplit two p.pair
  let roots := actualRealizedPairSplit_hasPaperRoots two p.pair
  let initial := (p.noneIso.dataIso.configurationEquiv d).symm
    (actualMixedOrbitPhysicalInitial M tau state)
  have binary := marked_native_weight_binary split p.small p.markedNone.previousLabels roots
    hd positive tau none initial
  have signRead : overlapAtomSign
      (definition514ActualComponentOneLayerMolecule
        ((canonicalSourceSplit split).retainedOwnerMolecule p.small) p.markedNone.previousLabels none).molecule.data =
        overlapAtomSign M.1.data :=
    overlapAtomSign_eq_of_moleculeDataIso p.noneIso.dataIso
  change markedActualNativeLocalWeight split p.small p.markedNone.previousLabels roots
    hd positive tau none initial = 0 ∨ _
  exact binary.imp id (fun equal => equal.trans signRead)

private def rawDensity {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ}
    (positive : 0 < epsilon) (tau : PositiveLayerWidth) (g : PhasePoint d → ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d M.1.data.incidence) : ℝ :=
  actualMixedOrbitMask M two supported permutation hd positive tau state *
    M.1.data.section14InputQ tau g state

private theorem rawDensity_integrable {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ}
    (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (schedule : M.1.data.incidence.Definition73AtomLinearization)
    (presentations : M.1.data.incidence.Definition73AtomBranchPresentationFamily)
    (g : PhasePoint d → ℝ) (gMeasurable : Measurable g) (gIntegrable : Integrable g volume) :
    Integrable (rawDensity M two supported permutation hd positive tau g)
      (schedule.definition73ScheduledRegularJointMeasure (d := d) presentations epsilon) := by
  have input := (actualMixedOrbit_maskedJoint_readback M two supported permutation hd positive
    tau schedule presentations g gMeasurable gIntegrable Set.univ MeasurableSet.univ).1
  have read : actualMixedOrbitRootJointTest M two supported permutation hd positive tau g Set.univ =
      rawDensity M two supported permutation hd positive tau g := by
    funext state
    unfold actualMixedOrbitRootJointTest rawDensity
    simp only [Set.mem_univ, ite_true]
  rw [read] at input
  exact input

/-- The measurable outer support correction of the actual signed joint
density, under its SAME original scheduled joint measure. The multiplier
contains the original O sign once; Q retains its original strict domain. -/
def actualCompletePointwiseNativeDensity {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ}
    (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (schedule : M.1.data.incidence.Definition73AtomLinearization)
    (presentations : M.1.data.incidence.Definition73AtomBranchPresentationFamily)
    (g : PhasePoint d → ℝ) : Definition73AllEdgeRealAssociatedVariables d M.1.data.incidence → ℝ :=
  (toMeasurable (schedule.definition73ScheduledRegularJointMeasure (d := d) presentations epsilon)
    {state | rawDensity M two supported permutation hd positive tau g state ≠ 0}).indicator
      (fun state => overlapAtomSign M.1.data * M.1.data.section14InputQ tau g state)

private theorem support_density_read {X : Type*} (weight input : X → ℝ) (sign : ℝ)
    (binary : ∀ state, weight state = 0 ∨ weight state = sign) :
    {state | weight state * input state ≠ 0}.indicator (fun state => sign * input state) =
      fun state => weight state * input state := by
  funext state
  by_cases nonzero : weight state * input state ≠ 0
  · rw [Set.indicator_of_mem nonzero]
    rcases binary state with zero | same
    · exact False.elim (nonzero (by rw [zero, zero_mul]))
    · rw [same]
  · rw [Set.indicator_of_notMem nonzero]
    exact (not_not.mp nonzero).symm

/-- The input correction is genuinely measurable and integrable and has
the same original joint density AE. Its all-state bounds use the true
binary mask, so the correction creates no new regular residual failure. -/
theorem actualCompletePointwiseNativeDensity_spec {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ}
    (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (schedule : M.1.data.incidence.Definition73AtomLinearization)
    (presentations : M.1.data.incidence.Definition73AtomBranchPresentationFamily)
    (g : PhasePoint d → ℝ) (gMeasurable : Measurable g) (gIntegrable : Integrable g volume) :
    let mu := schedule.definition73ScheduledRegularJointMeasure (d := d) presentations epsilon
    let J := fun state => actualMixedOrbitMask M two supported permutation hd positive tau state *
      M.1.data.section14InputQ tau g state
    let Jhat := actualCompletePointwiseNativeDensity M two supported permutation hd positive tau schedule presentations g
    Measurable Jhat ∧ Integrable Jhat mu ∧ Jhat =ᵐ[mu] J ∧
      (∀ state, M.1.data.section14InputQ tau g state = 0 → Jhat state = 0) ∧
      (∀ state, |Jhat state| ≤ |M.1.data.section14InputQ tau g state|) ∧
      ∀ state, |Jhat state - overlapAtomSign M.1.data * M.1.data.section14InputQ tau g state| ≤
        |J state - overlapAtomSign M.1.data * M.1.data.section14InputQ tau g state| := by
  dsimp only
  let mu := schedule.definition73ScheduledRegularJointMeasure (d := d) presentations epsilon
  let J := rawDensity M two supported permutation hd positive tau g
  let C : Set (Definition73AllEdgeRealAssociatedVariables d M.1.data.incidence) := {state | J state ≠ 0}
  let hull := toMeasurable mu C
  let Q := M.1.data.section14InputQ tau g
  let sign := overlapAtomSign M.1.data
  have originalL1 : Integrable J mu := rawDensity_integrable M two supported permutation hd positive tau
    schedule presentations g gMeasurable gIntegrable
  have supportNullMeasurable : NullMeasurableSet C mu :=
    (nullMeasurableSet_eq_fun originalL1.aestronglyMeasurable.aemeasurable aemeasurable_const).compl
  have hullAE : hull =ᵐ[mu] C := supportNullMeasurable.toMeasurable_ae_eq
  have measurableDensity : Measurable
      (actualCompletePointwiseNativeDensity M two supported permutation hd positive tau schedule presentations g) :=
    (measurable_const.mul (M.1.data.section14InputQ_measurable tau g gMeasurable)).indicator
      (measurableSet_toMeasurable mu C)
  have correctedAE : actualCompletePointwiseNativeDensity M two supported permutation hd positive tau
      schedule presentations g =ᵐ[mu] J := by
    have supportRead := support_density_read
      (actualMixedOrbitMask M two supported permutation hd positive tau) Q sign
      (mask_binary M two supported permutation hd positive tau)
    filter_upwards [hullAE] with state same
    change hull.indicator (fun state => sign * Q state) state = J state
    have member : state ∈ hull ↔ state ∈ C := Iff.of_eq same
    have sourceRead : C.indicator (fun state => sign * Q state) state = J state :=
      congrFun supportRead state
    by_cases inside : state ∈ C
    · rw [Set.indicator_of_mem (member.mpr inside)]
      rw [Set.indicator_of_mem inside] at sourceRead
      exact sourceRead
    · rw [Set.indicator_of_notMem (fun h => inside (member.mp h))]
      exact (not_not.mp inside).symm
  refine ⟨measurableDensity, originalL1.congr correctedAE.symm, correctedAE, ?_, ?_, ?_⟩
  · intro state zero
    change hull.indicator (fun state => sign * Q state) state = 0
    by_cases inside : state ∈ hull
    · rw [Set.indicator_of_mem inside, show Q state = 0 from zero, mul_zero]
    · exact Set.indicator_of_notMem inside _
  · intro state
    change |hull.indicator (fun state => sign * Q state) state| ≤ |Q state|
    by_cases inside : state ∈ hull
    · rw [Set.indicator_of_mem inside, abs_mul]
      have signAbs : |sign| = 1 := by
        simp only [sign, overlapAtomSign, abs_pow, abs_neg, abs_one, one_pow]
      rw [signAbs, one_mul]
    · rw [Set.indicator_of_notMem inside, abs_zero]
      exact abs_nonneg _
  · intro state
    change |hull.indicator (fun state => sign * Q state) state - sign * Q state| ≤
      |J state - sign * Q state|
    by_cases inside : state ∈ hull
    · rw [Set.indicator_of_mem inside, sub_self, abs_zero]
      exact abs_nonneg _
    · have sourceZero : J state = 0 := by
        by_contra nonzero
        exact inside (subset_toMeasurable mu C nonzero)
      rw [Set.indicator_of_notMem inside, sourceZero]

variable (hasAtom : Nonempty M.1.data.incidence.Atom)

private abbrev rootData := (actualFNativePaperGeometry parameters ell).rooted M supported hasAtom
private abbrev nativeBoundary := actualLeadingFullSourceBoundary M supported hasAtom

private def retainedRoot : FixedTopEdge (nativeBoundary M supported hasAtom).data.incidence := by
  let original := M.1.wellFormed.lineEndWellFormed.topEndOf
    (M.1.section14RootLine (rootData M supported hasAtom).uniqueRoot)
  have top : (nativeBoundary M supported hasAtom).data.incidence.IsTopEnd original.1 :=
    (M.1.section14RootBoundary_isEndOnSide_iff
      (rootData M supported hasAtom).uniqueRoot (rootData M supported hasAtom).connected
      hasAtom .top _).mpr original.2
  have fixed : original.1 ∈ (nativeBoundary M supported hasAtom).data.incidence.fixedEndEdges :=
    ((nativeBoundary M supported hasAtom).data.incidence.mem_fixedEndEdges _).mpr
      ((M.1.section14RootBoundary_fixed_iff
        (rootData M supported hasAtom).uniqueRoot (rootData M supported hasAtom).connected
        hasAtom _).mpr rfl)
  exact ⟨⟨original.1, top⟩, fixed⟩

private theorem retainedRoot_unique
    (edge : FixedTopEdge (nativeBoundary M supported hasAtom).data.incidence) :
    edge = retainedRoot M supported hasAtom := by
  apply Subtype.ext
  apply Subtype.ext
  exact (M.1.section14RootBoundary_fixed_iff
    (rootData M supported hasAtom).uniqueRoot (rootData M supported hasAtom).connected hasAtom _).mp
      (((nativeBoundary M supported hasAtom).data.incidence.mem_fixedEndEdges _).mp edge.2)

private def rootChart {d : ℕ} (tau : PositiveLayerWidth)
    (phase : PhasePoint d) : FixedTopPhase d (nativeBoundary M supported hasAtom).data.incidence :=
  fun _ => Kinetic.freeTransport (-((ell : ℝ) * (tau.1 : ℝ))) phase

private theorem rootChart_preserving {d : ℕ} (tau : PositiveLayerWidth) :
    MeasurePreserving (rootChart M supported hasAtom (d := d) tau) volume volume ∧
      MeasurableEmbedding (rootChart M supported hasAtom (d := d) tau) := by
  let B := nativeBoundary M supported hasAtom
  letI : Unique (FixedTopEdge B.data.incidence) :=
    { default := retainedRoot M supported hasAtom
      uniq := retainedRoot_unique M supported hasAtom }
  letI : Fintype (FixedTopEdge B.data.incidence) := Subtype.fintype _
  let chart := (MeasurableEquiv.funUnique (FixedTopEdge B.data.incidence) (PhasePoint d)).symm
  have preserving := (volume_preserving_funUnique (FixedTopEdge B.data.incidence) (PhasePoint d)).symm
    (MeasurableEquiv.funUnique (FixedTopEdge B.data.incidence) (PhasePoint d))
  have same : (Unique.fintype : Fintype (FixedTopEdge B.data.incidence)) =
      Subtype.fintype _ := Subsingleton.elim _ _
  rw [same] at preserving
  exact ⟨preserving.comp
      (Kinetic.measurePreserving_freeTransport (-((ell : ℝ) * (tau.1 : ℝ)))),
    chart.measurableEmbedding.comp
      (Kinetic.freeTransportMeasurableEquiv (-((ell : ℝ) * (tau.1 : ℝ)))).measurableEmbedding⟩

private def originalRootPhase {d : ℕ} (tau : PositiveLayerWidth)
    (state : Definition73AllEdgeRealAssociatedVariables d M.1.data.incidence) : PhasePoint d :=
  Kinetic.freeTransport ((ell : ℝ) * (tau.1 : ℝ))
    (state.1 (M.1.wellFormed.lineEndWellFormed.topEndOf
      (M.1.section14RootLine (rootData M supported hasAtom).uniqueRoot)).1)

private theorem originalRootPhase_measurable {d : ℕ} (tau : PositiveLayerWidth) :
    Measurable (originalRootPhase M supported hasAtom (d := d) tau) :=
  (Kinetic.measurable_freeTransport ((ell : ℝ) * (tau.1 : ℝ))).comp
    ((measurable_pi_apply (M.1.wellFormed.lineEndWellFormed.topEndOf
      (M.1.section14RootLine (rootData M supported hasAtom).uniqueRoot)).1).comp measurable_fst)

private def conditionalKernel {d : ℕ} (epsilon : ℝ) :
    Kernel (FixedTopPhase d (nativeBoundary M supported hasAtom).data.incidence)
      (Definition73AllEdgeRealAssociatedVariables d M.1.data.incidence) :=
  section14TopFixedKernel M.1 (rootData M supported hasAtom).uniqueRoot
    (rootData M supported hasAtom).connected hasAtom d epsilon

private theorem conditionalKernel_jointLaw {d : ℕ} (hd : 0 < d) {epsilon : ℝ}
    (positive : 0 < epsilon)
    (schedule : M.1.data.incidence.Definition73AtomLinearization)
    (presentations : M.1.data.incidence.Definition73AtomBranchPresentationFamily) :
    (schedule.definition73ScheduledRegularJointMeasure (d := d) presentations epsilon).map
      (fun state => (fixedTopReader
        (M := (nativeBoundary M supported hasAtom).data.incidence) state, state)) =
      (volume : Measure (FixedTopPhase d (nativeBoundary M supported hasAtom).data.incidence)) ⊗ₘ
        conditionalKernel M supported hasAtom epsilon := by
  let r := rootData M supported hasAtom
  let B := nativeBoundary M supported hasAtom
  let boundarySchedule := B.wellFormed.parentAcyclic.definition73AtomLinearization
  let family : B.data.incidence.Definition73AtomBranchPresentationFamily :=
    fun atom => M.1.section14RootBoundaryPresentationEquiv r.uniqueRoot r.connected hasAtom atom
      (presentations atom)
  have joint := section14TopFixedKernel_joint_source M.1 r.uniqueRoot r.connected hasAtom
    hd positive boundarySchedule family
  have original := actualLeadingFullSourceBoundary_jointMeasure (d := d)
    M supported hasAtom schedule boundarySchedule presentations hd positive
  change (boundarySchedule.definition73ScheduledRegularJointMeasure (d := d) family epsilon).map
    (fun state => (fixedTopReader state, state)) = _ at joint
  rw [original] at joint
  exact joint

private theorem conditionalKernel_readback {d : ℕ} {epsilon : ℝ} (positive : 0 < epsilon)
    (fixed : FixedTopPhase d (nativeBoundary M supported hasAtom).data.incidence) :
    ∀ᵐ state ∂conditionalKernel M supported hasAtom epsilon fixed,
      fixedTopReader (M := (nativeBoundary M supported hasAtom).data.incidence) state = fixed := by
  let r := rootData M supported hasAtom
  let B := nativeBoundary M supported hasAtom
  let ordered := B.wellFormed.parentAcyclic.definition73AtomLinearization
  have kernelLaw := section14TopFixedKernel_eq M.1 r.uniqueRoot r.connected hasAtom d positive
    ordered B.section14CanonicalPresentations
  change ∀ᵐ state ∂section14TopFixedKernel M.1 r.uniqueRoot r.connected hasAtom d epsilon fixed,
    fixedTopReader state = fixed
  rw [kernelLaw]
  exact retainedFixedTopKernel_ae_readback ordered B.wellFormed.linePathWellFormed
    B.section14CanonicalPresentations epsilon fixed

/-- The positive-atom conditional marginal of one original permutation.
It is an actual integral against the constructed boundary kernel, with the
same original whole density and physical root chart. No output mk is used. -/
def actualCompletePointwiseNativeRow {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ}
    (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (schedule : M.1.data.incidence.Definition73AtomLinearization)
    (presentations : M.1.data.incidence.Definition73AtomBranchPresentationFamily)
    (g : PhasePoint d → ℝ) (phase : PhasePoint d) : ℝ :=
  associatedIntegralEpsilonFactor d M.1.data epsilon *
    ∫ state, actualCompletePointwiseNativeDensity M two supported permutation hd positive tau
      schedule presentations g state
      ∂conditionalKernel M supported hasAtom epsilon (rootChart M supported hasAtom tau phase)

private theorem integral_marginal_integrable {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    (mu : Measure X) [SFinite mu] (K : Kernel X Y) [IsSFiniteKernel K]
    (F : Y → ℝ) (measurableF : Measurable F)
    (jointL1 : Integrable (fun pair : X × Y => F pair.2) (mu ⊗ₘ K)) :
    Integrable (fun fixed => ∫ state, F state ∂K fixed) mu := by
  have norms := (Measure.integrable_compProd_iff jointL1.aestronglyMeasurable).mp jointL1
  apply norms.2.mono measurableF.stronglyMeasurable.integral_kernel.aestronglyMeasurable
  exact ae_of_all _ fun fixed => (norm_integral_le_integral_norm _).trans_eq
    (Real.norm_of_nonneg (integral_nonneg_of_ae (ae_of_all _ fun _ => norm_nonneg _))).symm

private theorem density_compProd_integrable {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ}
    (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (schedule : M.1.data.incidence.Definition73AtomLinearization)
    (presentations : M.1.data.incidence.Definition73AtomBranchPresentationFamily)
    (g : PhasePoint d → ℝ) (gMeasurable : Measurable g) (gIntegrable : Integrable g volume) :
    Integrable (fun pair : FixedTopPhase d (nativeBoundary M supported hasAtom).data.incidence ×
        Definition73AllEdgeRealAssociatedVariables d M.1.data.incidence =>
      actualCompletePointwiseNativeDensity M two supported permutation hd positive tau
        schedule presentations g pair.2)
      ((volume : Measure (FixedTopPhase d (nativeBoundary M supported hasAtom).data.incidence)) ⊗ₘ
        conditionalKernel M supported hasAtom epsilon) := by
  let F := actualCompletePointwiseNativeDensity M two supported permutation hd positive tau schedule presentations g
  let mu := schedule.definition73ScheduledRegularJointMeasure (d := d) presentations epsilon
  let reader := fun state : Definition73AllEdgeRealAssociatedVariables d M.1.data.incidence =>
    (fixedTopReader (M := (nativeBoundary M supported hasAtom).data.incidence) state, state)
  have input := actualCompletePointwiseNativeDensity_spec M two supported permutation hd positive tau
    schedule presentations g gMeasurable gIntegrable
  have measurableReader : Measurable reader := measurable_fixedTopReader.prodMk measurable_id
  have testMeasurable : Measurable (fun pair : FixedTopPhase d (nativeBoundary M supported hasAtom).data.incidence ×
      Definition73AllEdgeRealAssociatedVariables d M.1.data.incidence => F pair.2) := input.1.comp measurable_snd
  have mapped : Integrable (fun pair : FixedTopPhase d (nativeBoundary M supported hasAtom).data.incidence ×
      Definition73AllEdgeRealAssociatedVariables d M.1.data.incidence => F pair.2) (mu.map reader) :=
    (integrable_map_measure testMeasurable.aestronglyMeasurable measurableReader.aemeasurable).mpr input.2.1
  have jointLaw : mu.map reader =
      (volume : Measure (FixedTopPhase d (nativeBoundary M supported hasAtom).data.incidence)) ⊗ₘ
        conditionalKernel M supported hasAtom epsilon :=
    conditionalKernel_jointLaw M supported hasAtom
      (lt_of_lt_of_le (by decide : 0 < 2) hd) positive schedule presentations
  rw [jointLaw] at mapped
  exact mapped

/-- The constructed positive-atom row is genuinely measurable at every
physical root and L1 from the original measurable L1 input. Neither L1 on
an arbitrary fixed fiber nor pointwise equality with the old row is assumed. -/
theorem actualCompletePointwiseNativeRow_measurable_integrable {d : ℕ}
    (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (schedule : M.1.data.incidence.Definition73AtomLinearization)
    (presentations : M.1.data.incidence.Definition73AtomBranchPresentationFamily)
    (g : PhasePoint d → ℝ) (gMeasurable : Measurable g) (gIntegrable : Integrable g volume) :
    Measurable (actualCompletePointwiseNativeRow M two supported permutation hasAtom hd positive tau
      schedule presentations g) ∧
      Integrable (actualCompletePointwiseNativeRow M two supported permutation hasAtom hd positive tau
        schedule presentations g) volume := by
  let B := nativeBoundary M supported hasAtom
  let K := conditionalKernel M supported hasAtom (d := d) epsilon
  let F := actualCompletePointwiseNativeDensity M two supported permutation hd positive tau schedule presentations g
  have input := actualCompletePointwiseNativeDensity_spec M two supported permutation hd positive tau
    schedule presentations g gMeasurable gIntegrable
  have marginalMeasurable : Measurable (fun fixed => ∫ state, F state ∂K fixed) :=
    input.1.stronglyMeasurable.integral_kernel.measurable
  have chart := rootChart_preserving M supported hasAtom (d := d) tau
  refine ⟨measurable_const.mul (marginalMeasurable.comp chart.1.measurable), ?_⟩
  letI : SigmaFinite (volume : Measure (PhasePoint d)) := by
    change SigmaFinite ((volume : Measure (Position d)).prod (volume : Measure (Velocity d)))
    infer_instance
  letI : SigmaFinite (volume : Measure (FixedTopPhase d B.data.incidence)) := by
    rw [volume_pi]
    exact Measure.pi.sigmaFinite _
  letI : IsSFiniteKernel K := isSFiniteKernel_section14TopFixedKernel M.1
    (rootData M supported hasAtom).uniqueRoot (rootData M supported hasAtom).connected hasAtom d epsilon
  have jointL1 := density_compProd_integrable M two supported permutation hasAtom hd positive tau
    schedule presentations g gMeasurable gIntegrable
  have marginalL1 := integral_marginal_integrable volume K F input.1 jointL1
  exact (chart.1.integrable_comp_of_integrable marginalL1).const_mul _

private theorem row_originalJoint_pairing {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ}
    (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (schedule : M.1.data.incidence.Definition73AtomLinearization)
    (presentations : M.1.data.incidence.Definition73AtomBranchPresentationFamily)
    (g : PhasePoint d → ℝ) (gMeasurable : Measurable g) (gIntegrable : Integrable g volume)
    (s : Set (PhasePoint d)) (hs : MeasurableSet s) :
    (∫ phase in s, actualCompletePointwiseNativeRow M two supported permutation hasAtom hd positive tau
        schedule presentations g phase ∂volume) =
      associatedIntegralEpsilonFactor d M.1.data epsilon *
        ∫ state, {state | originalRootPhase M supported hasAtom tau state ∈ s}.indicator
          (actualCompletePointwiseNativeDensity M two supported permutation hd positive tau
            schedule presentations g) state
          ∂schedule.definition73ScheduledRegularJointMeasure (d := d) presentations epsilon := by
  let B := nativeBoundary M supported hasAtom
  let K := conditionalKernel M supported hasAtom (d := d) epsilon
  let F := actualCompletePointwiseNativeDensity M two supported permutation hd positive tau schedule presentations g
  let mu := schedule.definition73ScheduledRegularJointMeasure (d := d) presentations epsilon
  let clock : ℝ := (ell : ℝ) * (tau.1 : ℝ)
  let marginal := fun fixed : FixedTopPhase d B.data.incidence => ∫ state, F state ∂K fixed
  let event : Set (FixedTopPhase d B.data.incidence ×
      Definition73AllEdgeRealAssociatedVariables d M.1.data.incidence) :=
    {pair | Kinetic.freeTransport clock (pair.1 (retainedRoot M supported hasAtom)) ∈ s}
  let test := event.indicator
    (fun pair : FixedTopPhase d B.data.incidence ×
      Definition73AllEdgeRealAssociatedVariables d M.1.data.incidence => F pair.2)
  let reader := fun state : Definition73AllEdgeRealAssociatedVariables d M.1.data.incidence =>
    (fixedTopReader (M := B.data.incidence) state, state)
  have eventMeasurable : MeasurableSet event := hs.preimage
    ((Kinetic.measurable_freeTransport clock).comp
      ((measurable_pi_apply (retainedRoot M supported hasAtom)).comp measurable_fst))
  have testL1 : Integrable test ((volume : Measure (FixedTopPhase d B.data.incidence)) ⊗ₘ K) :=
    (density_compProd_integrable M two supported permutation hasAtom hd positive tau
      schedule presentations g gMeasurable gIntegrable).indicator eventMeasurable
  letI : SigmaFinite (volume : Measure (PhasePoint d)) := by
    change SigmaFinite ((volume : Measure (Position d)).prod (volume : Measure (Velocity d)))
    infer_instance
  letI : SigmaFinite (volume : Measure (FixedTopPhase d B.data.incidence)) := by
    rw [volume_pi]
    exact Measure.pi.sigmaFinite _
  letI : IsSFiniteKernel K := isSFiniteKernel_section14TopFixedKernel M.1
    (rootData M supported hasAtom).uniqueRoot (rootData M supported hasAtom).connected hasAtom d epsilon
  have fubini : (∫ pair, test pair ∂((volume : Measure (FixedTopPhase d B.data.incidence)) ⊗ₘ K)) =
      ∫ fixed : FixedTopPhase d B.data.incidence,
        (if Kinetic.freeTransport clock (fixed (retainedRoot M supported hasAtom)) ∈ s
          then marginal fixed else 0) ∂volume := by
    rw [Measure.integral_compProd testL1]
    apply integral_congr_ae
    exact ae_of_all _ fun fixed => by
      change (∫ state, test (fixed, state) ∂K fixed) =
        if Kinetic.freeTransport clock (fixed (retainedRoot M supported hasAtom)) ∈ s
          then marginal fixed else 0
      by_cases member : Kinetic.freeTransport clock (fixed (retainedRoot M supported hasAtom)) ∈ s
      · rw [ite_eq_left member]
        apply integral_congr_ae
        exact ae_of_all _ fun state => Set.indicator_of_mem
          (show (fixed, state) ∈ event from member) _
      · rw [ite_eq_right member]
        calc
          _ = ∫ _state, (0 : ℝ) ∂K fixed := integral_congr_ae
            (ae_of_all _ fun state => Set.indicator_of_notMem
              (show (fixed, state) ∉ event from member) _)
          _ = 0 := integral_zero _ _
  have physicalPairing : (∫ phase in s, marginal (rootChart M supported hasAtom tau phase) ∂volume) =
      ∫ pair, test pair ∂((volume : Measure (FixedTopPhase d B.data.incidence)) ⊗ₘ K) := by
    rw [fubini]
    calc
      _ = ∫ phase, (if phase ∈ s then marginal (rootChart M supported hasAtom tau phase) else 0)
          ∂volume := by rw [← integral_indicator hs]; rfl
      _ = _ := by
        have chart := rootChart_preserving M supported hasAtom (d := d) tau
        have actual := chart.1.integral_comp chart.2
          (fun fixed : FixedTopPhase d B.data.incidence =>
            if Kinetic.freeTransport clock (fixed (retainedRoot M supported hasAtom)) ∈ s
              then marginal fixed else 0)
        simpa only [rootChart, clock, ← Kinetic.freeTransport_add, add_neg_cancel, Kinetic.freeTransport_zero]
          using actual
  have originalPairing : (∫ pair, test pair
      ∂((volume : Measure (FixedTopPhase d B.data.incidence)) ⊗ₘ K)) =
      ∫ state, {state | originalRootPhase M supported hasAtom tau state ∈ s}.indicator F state ∂mu := by
    have mapLaw : mu.map reader = (volume : Measure (FixedTopPhase d B.data.incidence)) ⊗ₘ K :=
      conditionalKernel_jointLaw M supported hasAtom
        (lt_of_lt_of_le (by decide : 0 < 2) hd) positive schedule presentations
    have measurableReader : Measurable reader := measurable_fixedTopReader.prodMk measurable_id
    have mappedL1 : Integrable test (mu.map reader) := by rw [mapLaw]; exact testL1
    calc
      _ = ∫ pair, test pair ∂mu.map reader := by rw [mapLaw]
      _ = ∫ state, test (reader state) ∂mu :=
        integral_map measurableReader.aemeasurable mappedL1.aestronglyMeasurable
      _ = _ := rfl
  change (∫ phase in s, associatedIntegralEpsilonFactor d M.1.data epsilon *
      marginal (rootChart M supported hasAtom tau phase) ∂volume) = _
  rw [integral_const_mul, physicalPairing, originalPairing]

/-- On every measurable physical root set the new measurable conditional
row reads the same original complete signed native permutation slot.
This is an integral readback, not a pointwise or arbitrary-fiber equality.
The original root, Q, scheduled joint measure and one epsilon factor remain. -/
theorem actualCompletePointwiseNativeRow_setIntegral_readback {d : ℕ}
    (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (schedule : M.1.data.incidence.Definition73AtomLinearization)
    (presentations : M.1.data.incidence.Definition73AtomBranchPresentationFamily)
    (g : PhasePoint d → ℝ) (gMeasurable : Measurable g) (gIntegrable : Integrable g volume)
    (s : Set (PhasePoint d)) (hs : MeasurableSet s) :
    (∫ phase in s, actualCompletePointwiseNativeRow M two supported permutation hasAtom hd positive tau
      schedule presentations g phase ∂volume) =
        ∫ phase in s, actualSingleOrbitTensorRow M two supported permutation hd positive tau g phase ∂volume := by
  have pairing := row_originalJoint_pairing M two supported permutation hasAtom hd positive tau
    schedule presentations g gMeasurable gIntegrable s hs
  have input := actualCompletePointwiseNativeDensity_spec M two supported permutation hd positive tau
    schedule presentations g gMeasurable gIntegrable
  have densityAE := input.2.2.1
  have originalRead : (∫ state,
      {state | originalRootPhase M supported hasAtom tau state ∈ s}.indicator
        (actualCompletePointwiseNativeDensity M two supported permutation hd positive tau schedule presentations g) state
      ∂schedule.definition73ScheduledRegularJointMeasure (d := d) presentations epsilon) =
      ∫ state, actualMixedOrbitRootJointTest M two supported permutation hd positive tau g s state
        ∂schedule.definition73ScheduledRegularJointMeasure (d := d) presentations epsilon := by
    apply integral_congr_ae
    filter_upwards [densityAE] with state equal
    change (if originalRootPhase M supported hasAtom tau state ∈ s then
      actualCompletePointwiseNativeDensity M two supported permutation hd positive tau schedule presentations g state
      else 0) = _
    change (if originalRootPhase M supported hasAtom tau state ∈ s then
      actualCompletePointwiseNativeDensity M two supported permutation hd positive tau schedule presentations g state
      else 0) =
      (if originalRootPhase M supported hasAtom tau state ∈ s then
        actualMixedOrbitMask M two supported permutation hd positive tau state *
          M.1.data.section14InputQ tau g state else 0)
    by_cases member : originalRootPhase M supported hasAtom tau state ∈ s
    · rw [ite_eq_left member, ite_eq_left member, equal]
    · rw [ite_eq_right member, ite_eq_right member]
  rw [originalRead] at pairing
  exact pairing.trans
    (actualMixedOrbit_maskedJoint_readback M two supported permutation hd positive tau
      schedule presentations g gMeasurable gIntegrable s hs).2.symm

end
end Boltzmann.Main.Section14ActualCompletePointwiseNativeStep
