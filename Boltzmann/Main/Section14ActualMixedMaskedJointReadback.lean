module

public import Boltzmann.HardSphere.Section14ActualMixedBodyReduction
public import Boltzmann.HardSphere.Section14ActualSingleOOrbit
public import Boltzmann.HardSphere.Section5ActualSingleOrbitIntegrable
public import Boltzmann.HardSphere.Section5CanonicalOutputIntegrability
public import Boltzmann.HardSphere.Section5MarkedActualGeometricProduct
public import Boltzmann.Molecule.Definition73ActualReductionCoordinateUniqueness
public import Boltzmann.Molecule.Definition73RegularExtensionIntegral
public import Boltzmann.Molecule.Definition73PhysicalInitialBottomCoordinates
public import Boltzmann.Molecule.Definition73IncidenceIsoRegularJoint
public import Boltzmann.Molecule.Section14CanonicalInputTransport
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# The actual mixed orbit as a masked original regular-joint integral

The mask is the original signed native multiplier: BODY, ordered O contact,
and AL-prime, with its overlap sign exactly once.  On its nonzero support the
actual physical cluster product supplies a reduction of the same molecule.
The original bottom-conditioned kernel is then Dirac at that actual state.
Off this support the integrand is zero; no converse from regular source to
BODY is used.  The complete all-bottom input, original root and epsilon
factor are retained.  These are the masked source terms in the I3 residual.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Main.Section14ActualMixedMaskedJointReadback

open Classical MeasureTheory ProbabilityTheory Set Boltzmann.Molecule Boltzmann.HardSphere
open Section5ActualAE.Topological Definition317ActualGeometricDynamics
open Section14ActualSingleOOrbit
open scoped NNReal BigOperators

noncomputable section

private theorem identity_equivFin_val {kind : CarrierKind} {count : ℕ}
    (identity : Identity kind count) : Identity.equivFin identity = identity.val := rfl

private theorem raw_joint_eq_bind {raw : RawIncidence} {d : ℕ}
    (schedule : raw.Definition73AtomLinearization)
    (presentations : raw.Definition73AtomBranchPresentationFamily) (epsilon : ℝ) :
    schedule.definition73ScheduledRegularJointMeasure (d := d) presentations epsilon =
      schedule.definition73RawBottomBoundaryKernel presentations epsilon ∘ₘ
        (volume : Measure (Definition73BottomEndPhaseConfiguration d raw)) := by
  unfold RawIncidence.Definition73AtomLinearization.definition73ScheduledRegularJointMeasure
  have same : Fintype.ofFinite raw.BottomEnd = Subtype.fintype raw.IsBottomEnd :=
    Subsingleton.elim _ _
  rw [same]

private theorem raw_joint_bottom_map {raw : RawIncidence} {d : ℕ}
    (schedule : raw.Definition73AtomLinearization) (hpath : raw.LinePathWellFormed)
    (presentations : raw.Definition73AtomBranchPresentationFamily) (epsilon : ℝ) :
    (schedule.definition73ScheduledRegularJointMeasure (d := d) presentations epsilon).map
        (fun state => definition73BottomEndPhaseRestriction state.1) =
      (volume : Measure (Definition73BottomEndPhaseConfiguration d raw)).restrict
        (definition73RegularExtensionBottomSet presentations epsilon Set.univ) := by
  have law := schedule.definition73ScheduledRegularJointMeasure_restrict_map_bottom
    (d := d) hpath presentations epsilon Set.univ MeasurableSet.univ
  simp only [Measure.restrict_univ] at law
  have same : Fintype.ofFinite raw.BottomEnd = Subtype.fintype raw.IsBottomEnd :=
    Subsingleton.elim _ _
  rw [same] at law
  exact law

private theorem integrable_bottom_indicators {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] (mu : Measure X) (nu : Measure Y)
    (reader : X → Y) (hreader : Measurable reader) (extension : Set Y)
    (bottomLaw : mu.map reader = nu.restrict extension)
    (weight : Y → ℝ) (weightL1 : Integrable weight nu)
    (domain rootSet : Set X) (hdomain : MeasurableSet domain) (hroot : MeasurableSet rootSet) :
    Integrable (rootSet.indicator (domain.indicator (fun state => weight (reader state)))) mu := by
  have mappedL1 : Integrable weight (mu.map reader) := by
    rw [bottomLaw]
    exact weightL1.restrict
  exact ((mappedL1.comp_measurable hreader).indicator hdomain).indicator hroot

private def chosenRootCoordinates {I X : Type*} [MeasurableSpace X]
    (root : I) (unique : ∀ other : I, other = root) : (I → X) ≃ᵐ X := by
  letI : Unique I := { default := root, uniq := unique }
  exact MeasurableEquiv.funUnique I X

private theorem chosenRootCoordinates_apply {I X : Type*} [MeasurableSpace X]
    (root : I) (unique : ∀ other : I, other = root) (input : I → X) :
    chosenRootCoordinates root unique input = input root := rfl

private theorem raw_productCoordinates_preserving {N layer : ℕ}
    (molecule : Definition57OneLayerMolecule layer)
    (within : ∀ line, molecule.molecule.labels line ∈ Finset.Icc 1 N) (d : ℕ) :
    MeasurePreserving (canonicalProductCoordinates molecule within d)
      (volume : Measure (Definition51FullConfiguration d N))
      ((volume : Measure (Configuration d molecule.molecule.data.incidence.lineCount)).prod
        (volume : Measure (Definition51ComplementConfiguration d
          (definition510Equation517LabeledMoleculeParticleSubset N molecule.molecule)))) := by
  have law := canonicalProductCoordinates_measurePreserving molecule within d
  have same : canonicalComplementLabelFintype
      (definition510Equation517LabeledMoleculeParticleSubset N molecule.molecule) =
      Boltzmann.Combinatorics.FiniteUndirectedMultigraph.keptVertexFintype
        (definition510Equation517LabeledMoleculeParticleSubset N molecule.molecule) :=
    Subsingleton.elim _ _
  rw [same] at law
  exact law

private theorem raw_bottom_clock_preserving {raw : RawIncidence} {d : ℕ} (origin : ℝ) :
    MeasurePreserving (definition73BottomClockOriginMeasurableEquiv (M := raw) (d := d) origin)
      (volume : Measure (Definition73BottomEndPhaseConfiguration d raw)) volume := by
  have law := measurePreserving_definition73BottomClockOriginMeasurableEquiv
    (M := raw) (d := d) origin
  have same : Fintype.ofFinite raw.BottomEnd = Subtype.fintype raw.IsBottomEnd :=
    Subsingleton.elim _ _
  rw [same] at law
  exact law

private def rawBottomCoordinates {raw : RawIncidence} (ends : raw.LineEndWellFormed)
    (d : ℕ) (origin : ℝ) :
    Definition73BottomEndPhaseConfiguration d raw ≃ᵐ Configuration d raw.lineCount :=
  (definition73BottomClockOriginMeasurableEquiv (M := raw) (d := d) origin).symm.trans
    (definition73BottomEndToNormalizedConfigurationMeasurableEquiv ends Identity.equivFin d)

private theorem rawBottomCoordinates_preserving {raw : RawIncidence}
    (ends : raw.LineEndWellFormed) (d : ℕ) (origin : ℝ) :
    MeasurePreserving (rawBottomCoordinates ends d origin) volume volume :=
  (measurePreserving_definition73BottomEndToNormalizedConfigurationMeasurableEquiv
    (d := d) ends Identity.equivFin).comp
      ((raw_bottom_clock_preserving (raw := raw) (d := d) origin).symm
        (definition73BottomClockOriginMeasurableEquiv (M := raw) (d := d) origin))

private theorem rawBottomCoordinates_apply {raw : RawIncidence}
    (ends : raw.LineEndWellFormed) {d : ℕ} (origin : ℝ)
    (bottom : Definition73BottomEndPhaseConfiguration d raw) (line : raw.Line) :
    rawBottomCoordinates ends d origin bottom (Identity.equivFin line) =
      Kinetic.freeTransport origin (bottom (ends.bottomEndOf line)) := by
  change definition73BottomEndToNormalizedConfigurationMeasurableEquiv ends Identity.equivFin d
      ((definition73BottomClockOriginMeasurableEquiv (M := raw) (d := d) origin).symm bottom)
      (Identity.equivFin line) = _
  exact definition73BottomEndToNormalizedConfigurationMeasurableEquiv_apply
    ends Identity.equivFin d
    ((definition73BottomClockOriginMeasurableEquiv (M := raw) (d := d) origin).symm bottom) line

private theorem raw_bottomCoordinates_transport {source target : MoleculeData} {d : ℕ}
    (iso : MoleculeDataIso source target) (sourceEnds : source.incidence.LineEndWellFormed)
    (targetEnds : target.incidence.LineEndWellFormed) (origin : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d source.incidence) :
    iso.configurationEquiv d
        (rawBottomCoordinates targetEnds d origin
          (definition73BottomEndPhaseRestriction
            ((iso.incidenceIso.definition73RealStateMeasurableEquiv d state).1))) =
      rawBottomCoordinates sourceEnds d origin (definition73BottomEndPhaseRestriction state.1) := by
  funext index
  obtain ⟨line, rfl⟩ := (Identity.equivFin : source.incidence.Line ≃ Fin source.incidence.lineCount).surjective index
  rw [iso.configurationEquiv_apply, iso.lineFinEquiv_apply]
  have indexRead : iso.incidenceIso.lineEquiv (Identity.equivFin.symm (Identity.equivFin line)) =
      iso.incidenceIso.lineEquiv line := congrArg iso.incidenceIso.lineEquiv
        (Identity.equivFin.symm_apply_apply line)
  rw [indexRead]
  have same : targetEnds = iso.incidenceIso.lineEndWellFormed sourceEnds :=
    Subsingleton.elim _ _
  calc
    _ = Kinetic.freeTransport origin
        ((iso.incidenceIso.definition73RealStateMeasurableEquiv d state).1
          (targetEnds.bottomEndOf (iso.incidenceIso.lineEquiv line)).1) := by
      simpa only [identity_equivFin_val, definition73BottomEndPhaseRestriction] using
        (rawBottomCoordinates_apply targetEnds origin
          (definition73BottomEndPhaseRestriction
            ((iso.incidenceIso.definition73RealStateMeasurableEquiv d state).1))
          (iso.incidenceIso.lineEquiv line))
    _ = Kinetic.freeTransport origin (state.1 (sourceEnds.bottomEndOf line).1) := by
      rw [same, iso.incidenceIso.bottomEndOf_map, RawIncidenceIso.coe_bottomEndEquiv,
        iso.incidenceIso.definition73RealStateMeasurableEquiv_phase]
    _ = _ := (rawBottomCoordinates_apply sourceEnds origin
      (definition73BottomEndPhaseRestriction state.1) line).symm

private theorem raw_line_top_phase {source target : RawIncidence} {d : ℕ}
    (iso : RawIncidenceIso source target) (sourceEnds : source.LineEndWellFormed)
    (targetEnds : target.LineEndWellFormed) (line : source.Line)
    (state : Definition73AllEdgeRealAssociatedVariables d source) :
    (iso.definition73RealStateMeasurableEquiv d state).1
        (targetEnds.topEndOf (iso.lineEquiv line)).1 = state.1 (sourceEnds.topEndOf line).1 := by
  have same : targetEnds = iso.lineEndWellFormed sourceEnds := Subsingleton.elim _ _
  rw [same, iso.topEndOf_map, RawIncidenceIso.coe_topEndEquiv,
    iso.definition73RealStateMeasurableEquiv_phase]

private theorem raw_line_top_phase_of_eq {source target : RawIncidence} {d : ℕ}
    (iso : RawIncidenceIso source target) (sourceEnds : source.LineEndWellFormed)
    (targetEnds : target.LineEndWellFormed) (line : source.Line) (targetLine : target.Line)
    (lineRead : targetLine = iso.lineEquiv line)
    (state : Definition73AllEdgeRealAssociatedVariables d source) :
    (iso.definition73RealStateMeasurableEquiv d state).1 (targetEnds.topEndOf targetLine).1 =
      state.1 (sourceEnds.topEndOf line).1 := by
  rw [lineRead]
  exact raw_line_top_phase iso sourceEnds targetEnds line state

private theorem integrable_pullback_product {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (mu : Measure X) (nu : Measure Y) (chart : X → Y) (preserving : MeasurePreserving chart mu nu)
    (weight density : Y → ℝ) (inputL1 : Integrable (fun y => weight y * density y) nu) :
    Integrable (fun x => weight (chart x) * density (chart x)) mu :=
  preserving.integrable_comp_of_integrable inputL1

private theorem ae_integral_of_active_dirac {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSingletonClass X]
    (mu : Measure Y) (K : Y → Measure X) (test : X → ℝ) (weight result : Y → ℝ)
    (activeStates : ∀ᵐ y ∂mu, weight y ≠ 0 →
      ∃ state, K y = Measure.dirac state ∧ test state = result y)
    (zeroFibers : ∀ y, weight y = 0 → test =ᵐ[K y] (fun _ => 0))
    (zeroResult : ∀ y, weight y = 0 → result y = 0) :
    (fun y => ∫ state, test state ∂K y) =ᵐ[mu] result := by
  filter_upwards [activeStates] with y activeState
  by_cases active : weight y ≠ 0
  · obtain ⟨state, fiber, read⟩ := activeState active
    rw [fiber, integral_dirac]
    exact read
  · have zero : weight y = 0 := not_not.mp active
    rw [integral_congr_ae (zeroFibers y zero), integral_zero, zeroResult y zero]

private def allMarked {parameters : Definition57Parameters} {ell : ℕ}
    (M : Definition57ExactF parameters ell 1) :
    Definition514MarkedExactFAtRoot parameters ell (Finset.Icc 1 1) where
  molecule := ⟨M.1, (definition57ExactIsFRepresentativeAtRoot_Icc_iff parameters ell 1 M.1).mpr M.2⟩
  previousLabels := M.1.labels.labelSet
  previousLabels_subset := Finset.Subset.refl _

variable {parameters : Definition57Parameters} {ell : ℕ}
  (M : Definition57ExactF parameters ell 1) (two : 2 ≤ parameters.Lambda)
  (supported : M.1.data.IsFull ∧ M.1.data.incidence.linkCount = 0)
  (permutation : NonrootLinePermutation
    (definition514QNormalizedMarkedExactFAtRoot (allMarked M)).molecule.1)

private abbrev presentation := actualSingleOOrbitPresentation M two supported permutation
private abbrev split := actualRealizedPairSplit two (presentation M two supported permutation).pair
private abbrev small := (presentation M two supported permutation).small
private abbrev marking := (presentation M two supported permutation).markedNone.previousLabels
private abbrev roots := actualRealizedPairSplit_hasPaperRoots two
  (presentation M two supported permutation).pair
private abbrev owner := (canonicalSourceSplit (split M two supported permutation)).retainedOwnerMolecule
  (small M two supported permutation)
private abbrev nativeM := definition514ActualComponentOneLayerMolecule
  (owner M two supported permutation) (marking M two supported permutation) none
private abbrev nativeData := (nativeM M two supported permutation).molecule.data
private abbrev ambientCount := M.1.data.incidence.particleLineNumber
private abbrev bounds := markedActualComponentBounds (split M two supported permutation)
  (small M two supported permutation) (marking M two supported permutation)
  (roots M two supported permutation) none
private abbrev deleted := markedActualDeletion (split M two supported permutation)
  (small M two supported permutation) (marking M two supported permutation)
  (roots M two supported permutation) none
private abbrev boundary := definition57ExactCanonicalCarrierBoundary_of_labels
  (nativeM M two supported permutation) (deleted M two supported permutation)
  (bounds M two supported permutation) (nativeM M two supported permutation).molecule.labels.injective

private theorem nativeEnds : (nativeData M two supported permutation).incidence.LineEndWellFormed :=
  (nativeM M two supported permutation).molecule.wellFormed.lineEndWellFormed

private def dataIso : MoleculeDataIso M.1.data (nativeData M two supported permutation) :=
  (presentation M two supported permutation).noneIso.dataIso

private def sourceRoot : RootLine M.1.data.layers :=
  let uniqueRoot := (definition57RootLabelsAreInitialSegment_one_iff M.1).mp M.2.1.2.2.1
  ⟨M.1.section14RootLine uniqueRoot, M.1.section14RootLine_isRoot uniqueRoot⟩

private def nativeRoot : RootLine (nativeData M two supported permutation).layers :=
  (dataIso M two supported permutation).rootLineEquiv (sourceRoot M)

private theorem nativeRoot_line :
    (nativeRoot M two supported permutation).1 =
      (dataIso M two supported permutation).incidenceIso.lineEquiv (sourceRoot M).1 := rfl

private theorem nativeRoot_unique (root : RootLine (nativeData M two supported permutation).layers) :
    root = nativeRoot M two supported permutation := by
  let iso := (dataIso M two supported permutation).rootLineEquiv
  apply iso.symm.injective
  change iso.symm root = iso.symm (iso (sourceRoot M))
  rw [iso.symm_apply_apply]
  apply Subtype.ext
  let uniqueRoot := (definition57RootLabelsAreInitialSegment_one_iff M.1).mp M.2.1.2.2.1
  exact uniqueRoot.1.unique (iso.symm root).2 (sourceRoot M).2

private theorem labels_full :
    (nativeM M two supported permutation).molecule.labels.labelSet =
      Finset.Icc 1 (ambientCount M) :=
  (presentation M two supported permutation).noneIso.labelSet_eq.trans
    (section5ActualOrderedRootNormalizedMolecule_labelSet _)

private abbrev complement (d : ℕ) := Definition51ComplementConfiguration d
  (definition510Equation517LabeledMoleculeParticleSubset (ambientCount M)
    (nativeM M two supported permutation).molecule)

private theorem complement_label_empty : IsEmpty (Definition51ComplementLabel
    (definition510Equation517LabeledMoleculeParticleSubset (ambientCount M)
      (nativeM M two supported permutation).molecule)) :=
  ⟨fun label => label.property
    ((mem_definition510Equation517LabeledMoleculeParticleSubset_iff _ label.val).mpr
      ((labels_full M two supported permutation).symm ▸ label.val.property))⟩

private theorem complement_subsingleton (d : ℕ) : Subsingleton (complement M two supported permutation d) := by
  letI := complement_label_empty M two supported permutation
  exact ⟨fun first second => funext fun label => isEmptyElim label⟩

private def productCoordinates (d : ℕ) : Definition51FullConfiguration d (ambientCount M) ≃ᵐ
    Configuration d (nativeData M two supported permutation).incidence.lineCount ×
      complement M two supported permutation d :=
  canonicalProductCoordinates (nativeM M two supported permutation) (bounds M two supported permutation) d

private theorem productCoordinates_preserving (d : ℕ) :
    MeasurePreserving (productCoordinates M two supported permutation d)
      (volume : Measure (Definition51FullConfiguration d (ambientCount M)))
      ((volume : Measure (Configuration d (nativeData M two supported permutation).incidence.lineCount)).prod
        (volume : Measure (complement M two supported permutation d))) :=
  raw_productCoordinates_preserving (nativeM M two supported permutation)
    (bounds M two supported permutation) d

private def physicalCoordinates (d : ℕ) :
    Definition51FullConfiguration d (ambientCount M) ≃ᵐ
      Configuration d (nativeData M two supported permutation).incidence.lineCount := by
  letI := complement_label_empty M two supported permutation
  letI := complement_subsingleton M two supported permutation d
  let chart := productCoordinates M two supported permutation d
  exact {
    toEquiv := {
      toFun := fun initial => (chart initial).1
      invFun := fun initial => chart.symm (initial, 0)
      left_inv := fun initial => chart.injective (by
        rw [chart.apply_symm_apply]
        exact Prod.ext rfl (Subsingleton.elim _ _))
      right_inv := fun initial => congrArg Prod.fst (chart.apply_symm_apply (initial, 0)) }
    measurable_toFun := measurable_fst.comp chart.measurable
    measurable_invFun := chart.symm.measurable.comp (measurable_id.prodMk measurable_const) }

private theorem physicalCoordinates_preserving (d : ℕ) :
    MeasurePreserving (physicalCoordinates M two supported permutation d) volume volume := by
  letI := complement_label_empty M two supported permutation
  letI : IsProbabilityMeasure (volume : Measure (complement M two supported permutation d)) := by
    change IsProbabilityMeasure
      (volume : Measure (Definition51ComplementLabel
        (definition510Equation517LabeledMoleculeParticleSubset (ambientCount M)
          (nativeM M two supported permutation).molecule) → PhasePoint d))
    rw [Measure.volume_pi_eq_dirac (0 : complement M two supported permutation d)]
    infer_instance
  exact (measurePreserving_fst (μ := volume)
    (ν := (volume : Measure (complement M two supported permutation d)))).comp
      (productCoordinates_preserving M two supported permutation d)

private theorem physicalCoordinates_apply {d : ℕ}
    (initial : Definition51FullConfiguration d (ambientCount M)) :
    physicalCoordinates M two supported permutation d initial =
      canonicalPhysicalInput (nativeM M two supported permutation) (bounds M two supported permutation) initial :=
  canonicalProductCoordinates_fst _ _ initial

private theorem physicalCoordinates_product_symm {d : ℕ}
    (initial : Configuration d (nativeData M two supported permutation).incidence.lineCount)
    (frozen : complement M two supported permutation d) :
    physicalCoordinates M two supported permutation d
        ((productCoordinates M two supported permutation d).symm (initial, frozen)) = initial :=
  congrArg Prod.fst ((productCoordinates M two supported permutation d).apply_symm_apply (initial, frozen))

private theorem physicalCoordinates_line {d : ℕ}
    (initial : Configuration d (nativeData M two supported permutation).incidence.lineCount)
    (line : (nativeData M two supported permutation).incidence.Line) :
    (physicalCoordinates M two supported permutation d).symm initial
        ⟨(nativeM M two supported permutation).molecule.labels line,
          bounds M two supported permutation line⟩ = initial (Identity.equivFin line) := by
  have read := canonicalPhysicalInput_line (nativeM M two supported permutation)
    (bounds M two supported permutation)
    ((physicalCoordinates M two supported permutation d).symm initial) line
  rw [← physicalCoordinates_apply, MeasurableEquiv.apply_symm_apply] at read
  exact read.symm

private theorem local_caps :
    ((deleted M two supported permutation).target.incidence.lineCollisionGraph
      (deleted M two supported permutation).wellFormed.atomsHaveTwoBottomPorts).Section4ComponentCaps
      parameters.Lambda parameters.Gamma := by
  apply canonicalDeleted_componentCaps_of_exactBounds (nativeM M two supported permutation)
    (deleted M two supported permutation) parameters
  exact (definition57ExactFAtRoot_canonicalComponentRestriction (owner M two supported permutation)
    (definition514ActualComponentSet (owner M two supported permutation)
      (marking M two supported permutation) none)).1.2.2.2.2.1

private abbrev localWeight {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (tau : PositiveLayerWidth) := markedActualComponentLocalWeight
  (split M two supported permutation) (small M two supported permutation)
  (marking M two supported permutation) (roots M two supported permutation) hd positive tau none

private abbrev nativeWeight {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (tau : PositiveLayerWidth) := markedActualNativeLocalWeight
  (split M two supported permutation) (small M two supported permutation)
  (marking M two supported permutation) (roots M two supported permutation) hd positive tau none

private def nativeFlow {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (tau : PositiveLayerWidth)
    (initial : Configuration d (nativeData M two supported permutation).incidence.lineCount) :=
  geometricTrajectory (deleted M two supported permutation) Identity.equivFin hd positive tau initial tau.1

private theorem weight_read {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (tau : PositiveLayerWidth)
    (initial : Configuration d (nativeData M two supported permutation).incidence.lineCount) :
    localWeight M two supported permutation hd positive tau
        ((physicalCoordinates M two supported permutation d).symm initial) =
      nativeWeight M two supported permutation hd positive tau initial := rfl

private theorem weight_body {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (tau : PositiveLayerWidth) (initial : Definition51FullConfiguration d (ambientCount M))
    (active : localWeight M two supported permutation hd positive tau initial ≠ 0) :
    clusterSupportIndicator (nativeM M two supported permutation) (boundary M two supported permutation)
      hd positive parameters.Lambda parameters.Gamma tau.1 initial ≠ 0 := by
  unfold localWeight markedActualComponentLocalWeight at active
  exact (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp active).1).2).1

private theorem ae_nativeReduction {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ}
    (positive : 0 < epsilon) (tau : PositiveLayerWidth) :
    let gamma := fun initial => Section5ActualAE.physicalClusterProductTrajectory (nativeM M two supported permutation)
      (boundary M two supported permutation) hd positive parameters.Lambda parameters.Gamma
      ((physicalCoordinates M two supported permutation d).symm initial)
    let origin : ℝ := ((ell : ℝ) - 1) * (tau.1 : ℝ)
    ∀ᵐ initial : Configuration d (nativeData M two supported permutation).incidence.lineCount ∂volume,
      nativeWeight M two supported permutation hd positive tau initial ≠ 0 →
      ∃ r : AssociatedTopologicalReduction (nativeData M two supported permutation) epsilon (gamma initial) tau.1,
        r.absoluteClockAtomTimes ∈ definition73RealAssociatedTimeDomain (nativeData M two supported permutation).layers tau ∧
        (∀ line, r.absoluteClockEdgePhase
          ((nativeEnds M two supported permutation).bottomEndOf line).1 =
            Kinetic.freeTransport (-origin) (initial (Identity.equivFin line))) ∧
        (∀ line, nativeFlow M two supported permutation hd positive tau initial (Identity.equivFin line) =
          Kinetic.freeTransport ((ell : ℝ) * (tau.1 : ℝ))
            (r.absoluteClockEdgePhase
              ((nativeEnds M two supported permutation).topEndOf line).1)) := by
  letI := complement_label_empty M two supported permutation
  let chart := productCoordinates M two supported permutation d
  have ambient := ae_markedActualComponentLocalWeight_mixedReduction
    (split M two supported permutation) (small M two supported permutation)
    (marking M two supported permutation) (roots M two supported permutation) none hd positive tau
  have histories := ae_canonicalClusterSupport_geometric_history
    (nativeM M two supported permutation) (deleted M two supported permutation) (bounds M two supported permutation)
    hd positive parameters.Lambda parameters.Gamma tau
    (canonicalPhysicalInput (nativeM M two supported permutation) (bounds M two supported permutation))
    (canonicalPhysicalInput_line _ _) (canonicalPhysicalInput_quasiMeasurePreserving _ _ d)
    (local_caps M two supported permutation)
  have joint := ((productCoordinates_preserving M two supported permutation d).symm chart).quasiMeasurePreserving.ae
      (ambient.and histories)
  haveI : SigmaFinite (volume : Measure (Configuration d (nativeData M two supported permutation).incidence.lineCount)) :=
    Measure.pi.sigmaFinite _
  have sections := Measure.ae_ae_of_ae_prod joint
  change ∀ᵐ initial : Configuration d (nativeData M two supported permutation).incidence.lineCount
      ∂(volume : Measure (Configuration d (nativeData M two supported permutation).incidence.lineCount)),
    ∀ᵐ frozen : complement M two supported permutation d
      ∂(volume : Measure (complement M two supported permutation d)), _ at sections
  rw [Measure.volume_pi_eq_dirac (0 : complement M two supported permutation d)] at sections
  simp only [ae_dirac_eq, Filter.eventually_pure] at sections
  filter_upwards [sections] with initial good
  have good' := good
  intro active
  have physicalActive : localWeight M two supported permutation hd positive tau
      ((physicalCoordinates M two supported permutation d).symm initial) ≠ 0 := by
    rw [weight_read]
    exact active
  obtain ⟨r, _, domain, bottoms, tops⟩ := good'.1 physicalActive
  refine ⟨r, domain, ?_, ?_⟩
  · intro line
    exact (bottoms line).trans (congrArg (Kinetic.freeTransport (-(((ell : ℝ) - 1) * (tau.1 : ℝ))))
      (physicalCoordinates_line M two supported permutation initial line))
  · intro line
    have same := good'.2 (weight_body M two supported permutation hd positive tau _ physicalActive) tau.1 le_rfl
    rw [← physicalCoordinates_apply, physicalCoordinates_product_symm] at same
    exact (congrFun same (Identity.equivFin line)).trans (tops line)

private theorem localIndex : Definition57ExactPaperOAtomIndexing (nativeM M two supported permutation) :=
  definition57ExactPaperOAtomIndexing_of_forest
  (nativeM M two supported permutation)
  ((definition514ActualComponentRestriction (owner M two supported permutation)
    (marking M two supported permutation) none).deletedClusterGraph_isForest_of_source
      (owner M two supported permutation).2.1.2.2.2.2.2)

private def allowedPairs :=
  (definition510PenroseAllowedPrime
    (retainedBaseOriginal (canonicalSourceSplit (split M two supported permutation)))
    _ parameters.Lambda two (canonicalSourceSplit (split M two supported permutation)).source.2.1).filter
      (fun overlap => markedActualAllowedOwner (canonicalSourceSplit (split M two supported permutation))
        (small M two supported permutation) (marking M two supported permutation) overlap = none)

private theorem allowed_read {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (tau : PositiveLayerWidth) (initial : Definition51FullConfiguration d (ambientCount M)) :
    markedActualAllowedMultiplier (canonicalSourceSplit (split M two supported permutation))
        (small M two supported permutation) (marking M two supported permutation) hd positive tau.1 initial none =
      ∏ overlap ∈ allowedPairs M two supported permutation,
        possibleOverlapNoninteractionFactor
          (retainedBaseOriginal (canonicalSourceSplit (split M two supported permutation)))
          hd positive parameters.Lambda parameters.Gamma tau.1 overlap initial := by
  unfold markedActualAllowedMultiplier allowedPairs
  rw [← markedActualAllowedPrime_map, Finset.prod_map]
  apply Finset.prod_congr rfl
  intro overlap _
  exact restrictedCBaseNoninteractionFactor_eq_original _ _ _ _ hd positive tau.1 initial overlap

private theorem allowed_norm {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (tau : PositiveLayerWidth) (initial : Definition51FullConfiguration d (ambientCount M)) :
    ‖markedActualAllowedMultiplier (canonicalSourceSplit (split M two supported permutation))
      (small M two supported permutation) (marking M two supported permutation) hd positive tau.1 initial none‖ ≤ 1 := by
  rw [allowed_read]
  have binary : (∏ overlap ∈ allowedPairs M two supported permutation,
      possibleOverlapNoninteractionFactor
        (retainedBaseOriginal (canonicalSourceSplit (split M two supported permutation)))
        hd positive parameters.Lambda parameters.Gamma tau.1 overlap initial) = 0 ∨
      (∏ overlap ∈ allowedPairs M two supported permutation,
        possibleOverlapNoninteractionFactor
          (retainedBaseOriginal (canonicalSourceSplit (split M two supported permutation)))
          hd positive parameters.Lambda parameters.Gamma tau.1 overlap initial) = 1 := by
    generalize allowedPairs M two supported permutation = overlaps
    induction overlaps using Finset.induction_on with
    | empty => exact Or.inr Finset.prod_empty
    | @insert overlap rest absent ih =>
        rw [Finset.prod_insert absent]
        rcases ih with zero | one
        · rw [zero, mul_zero]
          exact Or.inl rfl
        · rw [one, mul_one]
          unfold possibleOverlapNoninteractionFactor definition57PropositionIndicator
          split_ifs <;> norm_num
  rcases binary with zero | one
  · rw [zero]
    norm_num
  · rw [one]
    norm_num

private theorem localWeight_measurable {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ}
    (positive : 0 < epsilon) (tau : PositiveLayerWidth) :
    AEMeasurable (localWeight M two supported permutation hd positive tau) volume := by
  have capPositive : 1 ≤ parameters.Lambda := (by decide : 1 ≤ 2).trans two
  have body := aemeasurable_clusterSupportIndicator (nativeM M two supported permutation)
    (boundary M two supported permutation) hd positive parameters.Lambda parameters.Gamma capPositive tau
  have ordered := nullMeasurableSet_actualPaperOrderedContactEvent
    (nativeM M two supported permutation) (boundary M two supported permutation)
    hd positive parameters.Lambda parameters.Gamma capPositive tau (localIndex M two supported permutation)
  have orderedIndicator : AEMeasurable (fun initial : Definition51FullConfiguration d (ambientCount M) =>
      definition57PropositionIndicator (paperOrderedContactEvent (nativeM M two supported permutation)
        (boundary M two supported permutation) hd positive parameters.Lambda parameters.Gamma tau.1
        (localIndex M two supported permutation) initial)) volume := by
    convert (aemeasurable_const : AEMeasurable
      (fun _ : Definition51FullConfiguration d (ambientCount M) => (1 : ℝ)) volume).indicator₀ ordered using 1
    funext initial
    simp only [Set.indicator_apply, definition57PropositionIndicator]
    rfl
  have allowed := aemeasurable_actualPenroseNoninteractionProduct
    (retainedBaseOriginal (canonicalSourceSplit (split M two supported permutation)))
    hd positive parameters.Lambda parameters.Gamma capPositive tau (allowedPairs M two supported permutation)
  have allowed' : AEMeasurable (fun initial =>
      markedActualAllowedMultiplier (canonicalSourceSplit (split M two supported permutation))
        (small M two supported permutation) (marking M two supported permutation) hd positive tau.1 initial none) volume :=
    allowed.congr (ae_of_all _ fun initial => (allowed_read M two supported permutation hd positive tau initial).symm)
  exact (aemeasurable_const.mul (body.mul orderedIndicator)).mul allowed'

private theorem localWeight_norm {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ}
    (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (initial : Definition51FullConfiguration d (ambientCount M)) :
    ‖localWeight M two supported permutation hd positive tau initial‖ ≤ 1 := by
  have body : ‖clusterSupportIndicator (nativeM M two supported permutation)
      (boundary M two supported permutation) hd positive parameters.Lambda parameters.Gamma tau.1 initial‖ ≤ 1 := by
    simp only [clusterSupportIndicator, definition55_finiteIndicatorProduct_eq_indicator_forall]
    split_ifs <;> norm_num
  have ordered : ‖definition57PropositionIndicator
      (paperOrderedContactEvent (nativeM M two supported permutation) (boundary M two supported permutation)
        hd positive parameters.Lambda parameters.Gamma tau.1 (localIndex M two supported permutation) initial)‖ ≤ 1 := by
    unfold definition57PropositionIndicator
    split_ifs <;> norm_num
  have sign : ‖overlapAtomSign (nativeData M two supported permutation)‖ = 1 := by
    simp [overlapAtomSign, norm_pow]
  unfold localWeight markedActualComponentLocalWeight
  rw [norm_mul, norm_mul, sign, one_mul, norm_mul]
  exact (mul_le_mul (mul_le_mul body ordered (norm_nonneg _) (by norm_num))
    (allowed_norm M two supported permutation hd positive tau initial) (norm_nonneg _) (by norm_num)).trans (by norm_num)

private theorem nativeWeight_measurable {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ}
    (positive : 0 < epsilon) (tau : PositiveLayerWidth) :
    AEMeasurable (nativeWeight M two supported permutation hd positive tau) volume := by
  exact (localWeight_measurable M two supported permutation hd positive tau).comp_quasiMeasurePreserving
    ((physicalCoordinates_preserving M two supported permutation d).symm
      (physicalCoordinates M two supported permutation d)).quasiMeasurePreserving

private def tensor {data : MoleculeData} {d : ℕ} (g : PhasePoint d → ℝ)
    (initial : Configuration d data.incidence.lineCount) : ℝ :=
  ∏ line : data.incidence.Line, g (initial (Identity.equivFin line))

private theorem tensor_integrable {data : MoleculeData} {d : ℕ}
    (g : PhasePoint d → ℝ) (gIntegrable : Integrable g volume) :
    Integrable (tensor (data := data) g) volume := by
  have full : Integrable (fun initial : Configuration d data.incidence.lineCount =>
      ∏ index : Fin data.incidence.lineCount, g (initial index)) volume := by
    rw [volume_pi]
    exact Integrable.fintype_prod_dep (fun _ => gIntegrable)
  convert full using 1
  funext initial
  exact Equiv.prod_comp (Identity.equivFin : data.incidence.Line ≃ Fin data.incidence.lineCount)
    (fun index => g (initial index))

private theorem raw_inputQ_bottom {data : MoleculeData} {d : ℕ}
    (ends : data.incidence.LineEndWellFormed) (layer : ℕ)
    (lowest : data.layers.bounds.ellLo = layer) (tau : PositiveLayerWidth)
    (g : PhasePoint d → ℝ) (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (domain : state.2 ∈ definition73RealAssociatedTimeDomain data.layers tau) :
    data.section14InputQ tau g state =
      tensor (data := data) g
        (rawBottomCoordinates ends d (((layer : ℝ) - 1) * (tau.1 : ℝ))
          (definition73BottomEndPhaseRestriction state.1)) := by
  unfold MoleculeData.section14InputQ
  rw [ite_eq_left domain, lowest]
  unfold tensor
  rw [← ends.lineEquivBottomEnd.prod_comp]
  apply Finset.prod_congr rfl
  intro line _
  exact (congrArg g (rawBottomCoordinates_apply ends
    (((layer : ℝ) - 1) * (tau.1 : ℝ))
    (definition73BottomEndPhaseRestriction state.1) line)).symm

private theorem weighted_tensor_integrable {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ}
    (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (g : PhasePoint d → ℝ) (gIntegrable : Integrable g volume) :
    Integrable (fun initial => nativeWeight M two supported permutation hd positive tau initial *
      tensor (data := nativeData M two supported permutation) g initial) volume := by
  apply (tensor_integrable (data := nativeData M two supported permutation) g gIntegrable).bdd_mul
    (nativeWeight_measurable M two supported permutation hd positive tau).aestronglyMeasurable (c := 1)
  exact ae_of_all _ fun initial =>
    localWeight_norm M two supported permutation hd positive tau
      ((physicalCoordinates M two supported permutation d).symm initial)

private def bottomCoordinates (d : ℕ) (tau : PositiveLayerWidth) :
    Definition73BottomEndPhaseConfiguration d (nativeData M two supported permutation).incidence ≃ᵐ
      Configuration d (nativeData M two supported permutation).incidence.lineCount :=
  rawBottomCoordinates (nativeEnds M two supported permutation)
    d (((ell : ℝ) - 1) * (tau.1 : ℝ))

private theorem bottomCoordinates_eq_raw (d : ℕ) (tau : PositiveLayerWidth) :
    bottomCoordinates M two supported permutation d tau =
      rawBottomCoordinates (nativeEnds M two supported permutation) d
        (((ell : ℝ) - 1) * (tau.1 : ℝ)) := rfl

private theorem bottomCoordinates_preserving (d : ℕ) (tau : PositiveLayerWidth) :
    MeasurePreserving (bottomCoordinates M two supported permutation d tau) volume volume :=
  rawBottomCoordinates_preserving
    (nativeEnds M two supported permutation) d
    (((ell : ℝ) - 1) * (tau.1 : ℝ))

private theorem bottomCoordinates_apply {d : ℕ} (tau : PositiveLayerWidth)
    (bottom : Definition73BottomEndPhaseConfiguration d (nativeData M two supported permutation).incidence)
    (line : (nativeData M two supported permutation).incidence.Line) :
    bottomCoordinates M two supported permutation d tau bottom (Identity.equivFin line) =
      Kinetic.freeTransport (((ell : ℝ) - 1) * (tau.1 : ℝ))
        (bottom ((nativeEnds M two supported permutation).bottomEndOf line)) :=
  rawBottomCoordinates_apply _ _ bottom line

private theorem reduction_bottom {d : ℕ} (_hd : 2 ≤ d) {epsilon : ℝ} (_positive : 0 < epsilon)
    (tau : PositiveLayerWidth)
    (initial : Configuration d (nativeData M two supported permutation).incidence.lineCount)
    {gamma : RawTrajectory d (nativeData M two supported permutation).incidence.lineCount}
    (r : AssociatedTopologicalReduction (nativeData M two supported permutation) epsilon gamma tau.1)
    (bottoms : ∀ line, r.absoluteClockEdgePhase
      ((nativeEnds M two supported permutation).bottomEndOf line).1 =
        Kinetic.freeTransport (-(((ell : ℝ) - 1) * (tau.1 : ℝ))) (initial (Identity.equivFin line))) :
    definition73BottomEndPhaseRestriction r.absoluteClockEdgePhase =
      (bottomCoordinates M two supported permutation d tau).symm initial := by
  apply (bottomCoordinates M two supported permutation d tau).injective
  rw [MeasurableEquiv.apply_symm_apply]
  funext index
  obtain ⟨line, rfl⟩ := (Identity.equivFin : (nativeData M two supported permutation).incidence.Line ≃
    Fin (nativeData M two supported permutation).incidence.lineCount).surjective index
  rw [bottomCoordinates_apply]
  change Kinetic.freeTransport (((ell : ℝ) - 1) * (tau.1 : ℝ))
    (r.absoluteClockEdgePhase
      ((nativeEnds M two supported permutation).bottomEndOf line).1) = _
  rw [bottoms, ← Kinetic.freeTransport_add, add_neg_cancel, Kinetic.freeTransport_zero]

private def nativeRootPhase {d : ℕ} (tau : PositiveLayerWidth)
    (state : Definition73AllEdgeRealAssociatedVariables d (nativeData M two supported permutation).incidence) : PhasePoint d :=
  Kinetic.freeTransport ((ell : ℝ) * (tau.1 : ℝ))
    (state.1 ((nativeEnds M two supported permutation).topEndOf
      (nativeRoot M two supported permutation).1).1)

private def nativeJointTest {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (tau : PositiveLayerWidth) (g : PhasePoint d → ℝ) (s : Set (PhasePoint d))
    (state : Definition73AllEdgeRealAssociatedVariables d (nativeData M two supported permutation).incidence) : ℝ :=
  if nativeRootPhase M two supported permutation tau state ∈ s then
    nativeWeight M two supported permutation hd positive tau
        (bottomCoordinates M two supported permutation d tau
          (definition73BottomEndPhaseRestriction state.1)) *
      (nativeData M two supported permutation).section14InputQ tau g state
  else 0

private def markedTensor {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (tau : PositiveLayerWidth) (g : PhasePoint d → ℝ) (s : Set (PhasePoint d))
    (initial : Configuration d (nativeData M two supported permutation).incidence.lineCount) : ℝ :=
  if nativeFlow M two supported permutation hd positive tau initial
      (Identity.equivFin (nativeRoot M two supported permutation).1) ∈ s then
    nativeWeight M two supported permutation hd positive tau initial * tensor (data := nativeData M two supported permutation) g initial
  else 0

private theorem inputQ_bottom {d : ℕ} (tau : PositiveLayerWidth) (g : PhasePoint d → ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d (nativeData M two supported permutation).incidence)
    (domain : state.2 ∈ definition73RealAssociatedTimeDomain (nativeData M two supported permutation).layers tau) :
    (nativeData M two supported permutation).section14InputQ tau g state =
      tensor (data := nativeData M two supported permutation) g (bottomCoordinates M two supported permutation d tau
        (definition73BottomEndPhaseRestriction state.1)) :=
  raw_inputQ_bottom (nativeEnds M two supported permutation)
    ell (nativeM M two supported permutation).lowestLayer_eq tau g state domain

private def bottomWeight {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ}
    (positive : 0 < epsilon) (tau : PositiveLayerWidth) (g : PhasePoint d → ℝ)
    (bottom : Definition73BottomEndPhaseConfiguration d (nativeData M two supported permutation).incidence) : ℝ :=
  nativeWeight M two supported permutation hd positive tau
      (bottomCoordinates M two supported permutation d tau bottom) *
    tensor (data := nativeData M two supported permutation) g (bottomCoordinates M two supported permutation d tau bottom)

private abbrev nativeDomain {d : ℕ} (tau : PositiveLayerWidth) :
    Set (Definition73AllEdgeRealAssociatedVariables d (nativeData M two supported permutation).incidence) :=
  {state | state.2 ∈ definition73RealAssociatedTimeDomain
    (nativeData M two supported permutation).layers tau}

private abbrev nativeRootSet {d : ℕ} (tau : PositiveLayerWidth) (s : Set (PhasePoint d)) :
    Set (Definition73AllEdgeRealAssociatedVariables d (nativeData M two supported permutation).incidence) :=
  {state | nativeRootPhase M two supported permutation tau state ∈ s}

private theorem nativeJointTest_indicator {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ}
    (positive : 0 < epsilon) (tau : PositiveLayerWidth) (g : PhasePoint d → ℝ)
    (s : Set (PhasePoint d))
    (state : Definition73AllEdgeRealAssociatedVariables d (nativeData M two supported permutation).incidence) :
    (nativeRootSet M two supported permutation tau s).indicator
        ((nativeDomain M two supported permutation tau).indicator
          (fun state => bottomWeight M two supported permutation hd positive tau g
            (definition73BottomEndPhaseRestriction state.1))) state =
      nativeJointTest M two supported permutation hd positive tau g s state := by
  by_cases rootMember : state ∈ nativeRootSet M two supported permutation tau s
  · rw [Set.indicator_of_mem rootMember]
    change nativeRootPhase M two supported permutation tau state ∈ s at rootMember
    by_cases member : state ∈ nativeDomain M two supported permutation tau
    · rw [Set.indicator_of_mem member]
      change state.2 ∈ definition73RealAssociatedTimeDomain
        (nativeData M two supported permutation).layers tau at member
      unfold nativeJointTest
      rw [ite_eq_left rootMember, inputQ_bottom M two supported permutation tau g state member]
      rfl
    · rw [Set.indicator_of_notMem member]
      change state.2 ∉ definition73RealAssociatedTimeDomain
        (nativeData M two supported permutation).layers tau at member
      unfold nativeJointTest MoleculeData.section14InputQ
      rw [ite_eq_left rootMember, ite_eq_right member, mul_zero]
  · rw [Set.indicator_of_notMem rootMember]
    change nativeRootPhase M two supported permutation tau state ∉ s at rootMember
    unfold nativeJointTest
    rw [ite_eq_right rootMember]

private theorem bottomWeight_integrable {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ}
    (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (g : PhasePoint d → ℝ) (gIntegrable : Integrable g volume) :
    Integrable (bottomWeight M two supported permutation hd positive tau g) volume := by
  change Integrable (fun bottom =>
    nativeWeight M two supported permutation hd positive tau
        (bottomCoordinates M two supported permutation d tau bottom) *
      tensor (data := nativeData M two supported permutation) g
        (bottomCoordinates M two supported permutation d tau bottom)) volume
  exact integrable_pullback_product volume volume
    (bottomCoordinates M two supported permutation d tau)
    (bottomCoordinates_preserving M two supported permutation d tau)
    (nativeWeight M two supported permutation hd positive tau)
    (tensor (data := nativeData M two supported permutation) g)
    (weighted_tensor_integrable M two supported permutation hd positive tau g gIntegrable)

private theorem nativeJointTest_integrable {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ}
    (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (schedule : (nativeData M two supported permutation).incidence.Definition73AtomLinearization)
    (presentations : (nativeData M two supported permutation).incidence.Definition73AtomBranchPresentationFamily)
    (g : PhasePoint d → ℝ) (gIntegrable : Integrable g volume)
    (s : Set (PhasePoint d)) (hs : MeasurableSet s) :
    Integrable (nativeJointTest M two supported permutation hd positive tau g s)
      (schedule.definition73ScheduledRegularJointMeasure presentations epsilon) := by
  have domainMeasurable : MeasurableSet (nativeDomain M two supported permutation (d := d) tau) :=
    (measurableSet_definition73RealAssociatedTimeDomain
      (nativeData M two supported permutation).layers tau).preimage measurable_snd
  have rootMeasurable : MeasurableSet (nativeRootSet M two supported permutation tau s) :=
    hs.preimage ((Kinetic.measurable_freeTransport _).comp
      ((measurable_pi_apply _).comp measurable_fst))
  have original := integrable_bottom_indicators
    (schedule.definition73ScheduledRegularJointMeasure (d := d) presentations epsilon) volume
    (fun state => definition73BottomEndPhaseRestriction state.1)
    (measurable_definition73BottomEndPhaseRestriction.comp measurable_fst)
    (definition73RegularExtensionBottomSet presentations epsilon Set.univ)
    (raw_joint_bottom_map schedule
      (nativeM M two supported permutation).molecule.wellFormed.linePathWellFormed presentations epsilon)
    (bottomWeight M two supported permutation hd positive tau g)
    (bottomWeight_integrable M two supported permutation hd positive tau g gIntegrable)
    (nativeDomain M two supported permutation tau) (nativeRootSet M two supported permutation tau s)
    domainMeasurable rootMeasurable
  exact original.congr (ae_of_all _ fun state =>
    nativeJointTest_indicator M two supported permutation hd positive tau g s state)

private theorem nativeJointTest_reduction {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ}
    (positive : 0 < epsilon) (tau : PositiveLayerWidth) (g : PhasePoint d → ℝ) (s : Set (PhasePoint d))
    (initial : Configuration d (nativeData M two supported permutation).incidence.lineCount)
    {gamma : RawTrajectory d (nativeData M two supported permutation).incidence.lineCount}
    (r : AssociatedTopologicalReduction (nativeData M two supported permutation) epsilon gamma tau.1)
    (domain : r.absoluteClockAtomTimes ∈ definition73RealAssociatedTimeDomain
      (nativeData M two supported permutation).layers tau)
    (bottomRead : definition73BottomEndPhaseRestriction r.absoluteClockEdgePhase =
      (bottomCoordinates M two supported permutation d tau).symm initial)
    (tops : ∀ line, nativeFlow M two supported permutation hd positive tau initial (Identity.equivFin line) =
      Kinetic.freeTransport ((ell : ℝ) * (tau.1 : ℝ))
        (r.absoluteClockEdgePhase
          ((nativeEnds M two supported permutation).topEndOf line).1)) :
    nativeJointTest M two supported permutation hd positive tau g s
        (r.absoluteClockEdgePhase, r.absoluteClockAtomTimes) =
      markedTensor M two supported permutation hd positive tau g s initial := by
  have rootRead : nativeRootPhase M two supported permutation tau
      (r.absoluteClockEdgePhase, r.absoluteClockAtomTimes) =
      nativeFlow M two supported permutation hd positive tau initial
        (Identity.equivFin (nativeRoot M two supported permutation).1) :=
    (tops (nativeRoot M two supported permutation).1).symm
  have coordinateRead := congrArg (bottomCoordinates M two supported permutation d tau) bottomRead
  rw [MeasurableEquiv.apply_symm_apply] at coordinateRead
  unfold nativeJointTest markedTensor
  rw [rootRead, inputQ_bottom M two supported permutation tau g _ domain, coordinateRead]

private theorem ae_nativeActive_kernel_state {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ}
    (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (schedule : (nativeData M two supported permutation).incidence.Definition73AtomLinearization)
    (presentations : (nativeData M two supported permutation).incidence.Definition73AtomBranchPresentationFamily)
    (g : PhasePoint d → ℝ) (s : Set (PhasePoint d)) :
    ∀ᵐ bottom : Definition73BottomEndPhaseConfiguration d (nativeData M two supported permutation).incidence ∂volume,
      nativeWeight M two supported permutation hd positive tau
        (bottomCoordinates M two supported permutation d tau bottom) ≠ 0 →
      ∃ state, schedule.definition73RawBottomBoundaryKernel presentations epsilon bottom = Measure.dirac state ∧
        nativeJointTest M two supported permutation hd positive tau g s state =
          markedTensor M two supported permutation hd positive tau g s
            (bottomCoordinates M two supported permutation d tau bottom) := by
  have reductions := (bottomCoordinates_preserving M two supported permutation d tau).quasiMeasurePreserving.ae
    (ae_nativeReduction M two supported permutation hd positive tau)
  have diracs := schedule.ae_definition73RawBottomBoundaryKernel_eq_dirac_of_actualReduction
    (nativeM M two supported permutation).molecule.wellFormed.linePathWellFormed presentations
    (lt_of_lt_of_le (by decide : 0 < 2) hd) positive
  filter_upwards [reductions, diracs] with bottom reduction dirac
  intro active
  let initial := bottomCoordinates M two supported permutation d tau bottom
  obtain ⟨r, domain, bottoms, tops⟩ := reduction active
  have bottomRead := reduction_bottom M two supported permutation hd positive tau initial r bottoms
  have boundaryRead := bottomRead
  rw [MeasurableEquiv.symm_apply_apply] at boundaryRead
  refine ⟨(r.absoluteClockEdgePhase, r.absoluteClockAtomTimes), ?_, ?_⟩
  · exact dirac (nativeData M two supported permutation).incidence.lineCount
      (Section5ActualAE.physicalClusterProductTrajectory (nativeM M two supported permutation)
        (boundary M two supported permutation) hd positive parameters.Lambda parameters.Gamma
        ((physicalCoordinates M two supported permutation d).symm initial)) tau.1 r boundaryRead
  · exact nativeJointTest_reduction M two supported permutation hd positive tau g s
      initial r domain bottomRead tops

private theorem nativeJointTest_zero_of_bottom {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ}
    (positive : 0 < epsilon) (tau : PositiveLayerWidth) (g : PhasePoint d → ℝ) (s : Set (PhasePoint d))
    (bottom : Definition73BottomEndPhaseConfiguration d (nativeData M two supported permutation).incidence)
    (zero : nativeWeight M two supported permutation hd positive tau
      (bottomCoordinates M two supported permutation d tau bottom) = 0)
    (state : Definition73AllEdgeRealAssociatedVariables d (nativeData M two supported permutation).incidence)
    (bottomRead : definition73BottomEndPhaseRestriction state.1 = bottom) :
    nativeJointTest M two supported permutation hd positive tau g s state = 0 := by
  unfold nativeJointTest
  rw [bottomRead]
  split_ifs <;> simp only [zero, zero_mul]

private theorem nativeJointTest_zeroFiber {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ}
    (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (schedule : (nativeData M two supported permutation).incidence.Definition73AtomLinearization)
    (presentations : (nativeData M two supported permutation).incidence.Definition73AtomBranchPresentationFamily)
    (g : PhasePoint d → ℝ) (s : Set (PhasePoint d))
    (bottom : Definition73BottomEndPhaseConfiguration d (nativeData M two supported permutation).incidence)
    (zero : nativeWeight M two supported permutation hd positive tau
      (bottomCoordinates M two supported permutation d tau bottom) = 0) :
    (nativeJointTest M two supported permutation hd positive tau g s) =ᵐ[
      schedule.definition73RawBottomBoundaryKernel presentations epsilon bottom] (fun _ => 0) := by
  have boundaries := schedule.definition73RawBottomBoundaryKernel_ae_bottomEndPhase
    (nativeM M two supported permutation).molecule.wellFormed.linePathWellFormed presentations epsilon bottom
  filter_upwards [boundaries] with state bottomRead
  exact nativeJointTest_zero_of_bottom M two supported permutation hd positive tau g s bottom zero state bottomRead

private theorem markedTensor_of_zero {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ}
    (positive : 0 < epsilon) (tau : PositiveLayerWidth) (g : PhasePoint d → ℝ) (s : Set (PhasePoint d))
    (initial : Configuration d (nativeData M two supported permutation).incidence.lineCount)
    (zero : nativeWeight M two supported permutation hd positive tau initial = 0) :
    markedTensor M two supported permutation hd positive tau g s initial = 0 := by
  unfold markedTensor
  split_ifs <;> simp only [zero, zero_mul]

private theorem ae_kernel_integral_nativeJointTest {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ}
    (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (schedule : (nativeData M two supported permutation).incidence.Definition73AtomLinearization)
    (presentations : (nativeData M two supported permutation).incidence.Definition73AtomBranchPresentationFamily)
    (g : PhasePoint d → ℝ) (s : Set (PhasePoint d)) :
    (fun bottom => ∫ state, nativeJointTest M two supported permutation hd positive tau g s state
      ∂schedule.definition73RawBottomBoundaryKernel presentations epsilon bottom) =ᵐ[volume]
      (fun bottom => markedTensor M two supported permutation hd positive tau g s
        (bottomCoordinates M two supported permutation d tau bottom)) :=
  ae_integral_of_active_dirac volume
    (fun bottom => schedule.definition73RawBottomBoundaryKernel presentations epsilon bottom)
    (nativeJointTest M two supported permutation hd positive tau g s)
    (fun bottom => nativeWeight M two supported permutation hd positive tau
      (bottomCoordinates M two supported permutation d tau bottom))
    (fun bottom => markedTensor M two supported permutation hd positive tau g s
      (bottomCoordinates M two supported permutation d tau bottom))
    (ae_nativeActive_kernel_state M two supported permutation hd positive tau schedule presentations g s)
    (fun bottom => nativeJointTest_zeroFiber M two supported permutation hd positive tau schedule presentations g s bottom)
    (fun bottom => markedTensor_of_zero M two supported permutation hd positive tau g s
      (bottomCoordinates M two supported permutation d tau bottom))

private theorem nativeJoint_signed_readback {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ}
    (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (schedule : (nativeData M two supported permutation).incidence.Definition73AtomLinearization)
    (presentations : (nativeData M two supported permutation).incidence.Definition73AtomBranchPresentationFamily)
    (g : PhasePoint d → ℝ) (gIntegrable : Integrable g volume)
    (s : Set (PhasePoint d)) (hs : MeasurableSet s) :
    Integrable (nativeJointTest M two supported permutation hd positive tau g s)
        (schedule.definition73ScheduledRegularJointMeasure presentations epsilon) ∧
      Integrable (markedTensor M two supported permutation hd positive tau g s) volume ∧
      (∫ state, nativeJointTest M two supported permutation hd positive tau g s state
        ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) =
        ∫ initial, markedTensor M two supported permutation hd positive tau g s initial := by
  let K := schedule.definition73RawBottomBoundaryKernel (d := d) presentations epsilon
  let F := nativeJointTest M two supported permutation hd positive tau g s
  have jointL1 := nativeJointTest_integrable M two supported permutation hd positive tau
    schedule presentations g gIntegrable s hs
  have jointEq := raw_joint_eq_bind (d := d) schedule presentations epsilon
  have compositionL1 : Integrable F (K ∘ₘ (volume : Measure
      (Definition73BottomEndPhaseConfiguration d (nativeData M two supported permutation).incidence))) := by
    rw [← jointEq]
    exact jointL1
  rw [Measure.comp_eq_comp_const_apply] at compositionL1
  have marginalL1 : Integrable (fun bottom => ∫ state, F state ∂K bottom) volume := by
    simpa only [Kernel.const_apply] using compositionL1.integral_comp
  have marginalLaw := ae_kernel_integral_nativeJointTest M two supported permutation hd positive tau
    schedule presentations g s
  have bottomMarkedL1 := marginalL1.congr marginalLaw
  have nativeMarkedL1 := ((bottomCoordinates_preserving M two supported permutation d tau).symm
    (bottomCoordinates M two supported permutation d tau)).integrable_comp_of_integrable bottomMarkedL1
  refine ⟨jointL1, ?_, ?_⟩
  · have same : ((fun bottom => markedTensor M two supported permutation hd positive tau g s
        (bottomCoordinates M two supported permutation d tau bottom)) ∘
          (bottomCoordinates M two supported permutation d tau).symm) =
        markedTensor M two supported permutation hd positive tau g s := by
      funext initial
      change markedTensor M two supported permutation hd positive tau g s
        (bottomCoordinates M two supported permutation d tau
          ((bottomCoordinates M two supported permutation d tau).symm initial)) = _
      rw [MeasurableEquiv.apply_symm_apply]
    rw [same] at nativeMarkedL1
    exact nativeMarkedL1
  · have integralLaw := Kernel.integral_comp compositionL1
    rw [← Measure.comp_eq_comp_const_apply, ← jointEq] at integralLaw
    simp only [Kernel.const_apply] at integralLaw
    exact integralLaw.trans ((integral_congr_ae marginalLaw).trans
      ((bottomCoordinates_preserving M two supported permutation d tau).integral_comp
        (bottomCoordinates M two supported permutation d tau).measurableEmbedding _))

private abbrev nativeOperator {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (tau : PositiveLayerWidth) := markedActualNativeLocalOperator
  (split M two supported permutation) (small M two supported permutation)
  (marking M two supported permutation) (roots M two supported permutation) hd positive tau none

private theorem weight_ambient {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (tau : PositiveLayerWidth) (initial : Definition51FullConfiguration d (ambientCount M)) :
    localWeight M two supported permutation hd positive tau initial =
      nativeWeight M two supported permutation hd positive tau
        (physicalCoordinates M two supported permutation d initial) := by
  have read := weight_read M two supported permutation hd positive tau
    (physicalCoordinates M two supported permutation d initial)
  rw [MeasurableEquiv.symm_apply_apply] at read
  exact read

private theorem operator_physical_read {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ}
    (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (density : Configuration d (nativeData M two supported permutation).incidence.lineCount → ℝ)
    (output : Configuration d (nativeData M two supported permutation).incidence.lineCount) :
    phaseFiberSumReal (canonicalGeometricUpdate (nativeM M two supported permutation)
        (deleted M two supported permutation) (bounds M two supported permutation) hd positive tau tau.1)
      (fun initial => localWeight M two supported permutation hd positive tau initial *
        density (physicalCoordinates M two supported permutation d initial))
      ((physicalCoordinates M two supported permutation d).symm output) =
        nativeOperator M two supported permutation hd positive tau density output := by
  have read := canonicalOperator_fixedComplement (nativeM M two supported permutation)
    (deleted M two supported permutation) (bounds M two supported permutation) hd positive tau tau.1
    (fun initial => localWeight M two supported permutation hd positive tau initial *
      density (physicalCoordinates M two supported permutation d initial)) output 0
  refine read.trans ?_
  unfold nativeOperator markedActualNativeLocalOperator
  apply tsum_congr
  intro initial
  change localWeight M two supported permutation hd positive tau
      ((physicalCoordinates M two supported permutation d).symm initial.val) *
        density (physicalCoordinates M two supported permutation d
          ((physicalCoordinates M two supported permutation d).symm initial.val)) =
      nativeWeight M two supported permutation hd positive tau initial.val * density initial.val
  rw [weight_read]
  exact congrArg (fun value => nativeWeight M two supported permutation hd positive tau initial.val * density value)
    ((physicalCoordinates M two supported permutation d).apply_symm_apply initial.val)

private theorem nativeOperator_integral {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ}
    (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (density : Configuration d (nativeData M two supported permutation).incidence.lineCount → ℝ)
    (inputL1 : Integrable (fun initial => nativeWeight M two supported permutation hd positive tau initial * density initial) volume) :
    Integrable (nativeOperator M two supported permutation hd positive tau density) volume ∧
      (∫ output, nativeOperator M two supported permutation hd positive tau density output) =
        ∫ initial, nativeWeight M two supported permutation hd positive tau initial * density initial := by
  let chart := physicalCoordinates M two supported permutation d
  let F := canonicalGeometricUpdate (nativeM M two supported permutation)
    (deleted M two supported permutation) (bounds M two supported permutation) hd positive tau tau.1
  let input := fun initial => localWeight M two supported permutation hd positive tau initial * density (chart initial)
  have physicalL1 : Integrable input volume := by
    have pulled := (physicalCoordinates_preserving M two supported permutation d).integrable_comp_of_integrable inputL1
    apply pulled.congr
    exact ae_of_all _ fun initial => congrArg (fun value => value * density (chart initial))
      (weight_ambient M two supported permutation hd positive tau initial).symm
  have laws := integrable_integral_canonicalWeightedOperator
    (nativeM M two supported permutation) (deleted M two supported permutation) (bounds M two supported permutation)
    hd positive parameters.Lambda parameters.Gamma tau (local_caps M two supported permutation)
    ((by decide : 1 ≤ 2).trans two) (localWeight M two supported permutation hd positive tau)
    (fun initial => density (chart initial))
    (weight_body M two supported permutation hd positive tau) physicalL1
  have outputL1 := ((physicalCoordinates_preserving M two supported permutation d).symm chart).integrable_comp_of_integrable laws.1
  refine ⟨outputL1.congr (ae_of_all _ fun output =>
    operator_physical_read M two supported permutation hd positive tau density output), ?_⟩
  calc
    _ = ∫ output, phaseFiberSumReal F input (chart.symm output) :=
      integral_congr_ae (ae_of_all _ fun output =>
        (operator_physical_read M two supported permutation hd positive tau density output).symm)
    _ = ∫ output, phaseFiberSumReal F input output :=
      ((physicalCoordinates_preserving M two supported permutation d).symm chart).integral_comp chart.symm.measurableEmbedding _
    _ = ∫ initial, input initial := laws.2
    _ = ∫ initial, nativeWeight M two supported permutation hd positive tau initial * density initial := by
      have same : input = fun initial => nativeWeight M two supported permutation hd positive tau (chart initial) * density (chart initial) := by
        funext initial
        exact congrArg (fun value => value * density (chart initial)) (weight_ambient M two supported permutation hd positive tau initial)
      rw [same]
      exact (physicalCoordinates_preserving M two supported permutation d).integral_comp chart.measurableEmbedding
        (fun initial : Configuration d (nativeData M two supported permutation).incidence.lineCount =>
          nativeWeight M two supported permutation hd positive tau initial * density initial)

private theorem fiber_indicator_read {d : ℕ} {X Y : Type*} (F : X → Y) (weight density : X → ℝ)
    (reader : Y → PhasePoint d) (s : Set (PhasePoint d)) (output : Y) :
    phaseFiberSumReal F (fun initial => weight initial *
        (if reader (F initial) ∈ s then density initial else 0)) output =
      (if reader output ∈ s then phaseFiberSumReal F (fun initial => weight initial * density initial) output else 0) := by
  by_cases member : reader output ∈ s
  · rw [ite_eq_left member]
    apply tsum_congr
    intro initial
    change weight initial.val * (if reader (F initial.val) ∈ s then density initial.val else 0) =
      weight initial.val * density initial.val
    rw [initial.property, ite_eq_left member]
  · rw [ite_eq_right member]
    unfold phaseFiberSumReal
    calc
      _ = ∑' _initial : { initial // F initial = output }, (0 : ℝ) := by
        apply tsum_congr
        intro initial
        change weight initial.val * (if reader (F initial.val) ∈ s then density initial.val else 0) = 0
        rw [initial.property, ite_eq_right member, mul_zero]
      _ = 0 := tsum_zero

private theorem nativeOperator_root_pairing {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ}
    (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (g : PhasePoint d → ℝ) (gIntegrable : Integrable g volume)
    (s : Set (PhasePoint d)) (hs : MeasurableSet s) :
    Integrable (nativeOperator M two supported permutation hd positive tau (tensor (data := nativeData M two supported permutation) g)) volume ∧
      (∫ output, if output (Identity.equivFin (nativeRoot M two supported permutation).1) ∈ s
          then nativeOperator M two supported permutation hd positive tau (tensor (data := nativeData M two supported permutation) g) output else 0) =
        ∫ initial, markedTensor M two supported permutation hd positive tau g s initial := by
  let data := nativeData M two supported permutation
  let schedule := (nativeM M two supported permutation).molecule.wellFormed.parentAcyclic.definition73AtomLinearization
  let presentations := (nativeM M two supported permutation).molecule.wellFormed.definition73AtomBranchPresentationFamily
  have source := nativeJoint_signed_readback M two supported permutation hd positive tau
    schedule presentations g gIntegrable s hs
  let density := fun initial => if nativeFlow M two supported permutation hd positive tau initial
    (Identity.equivFin (nativeRoot M two supported permutation).1) ∈ s then tensor (data := nativeData M two supported permutation) g initial else 0
  have markedL1 : Integrable (fun initial => nativeWeight M two supported permutation hd positive tau initial * density initial) volume := by
    convert source.2.1 using 1
    funext initial
    dsimp only [density, markedTensor]
    split_ifs <;> simp only [mul_zero]
  have whole := nativeOperator_integral M two supported permutation hd positive tau (tensor (data := nativeData M two supported permutation) g)
    (weighted_tensor_integrable M two supported permutation hd positive tau g gIntegrable)
  have marked := nativeOperator_integral M two supported permutation hd positive tau density markedL1
  refine ⟨whole.1, ?_⟩
  calc
    _ = ∫ output, nativeOperator M two supported permutation hd positive tau density output := by
      apply integral_congr_ae
      exact ae_of_all _ fun output =>
        (fiber_indicator_read (nativeFlow M two supported permutation hd positive tau)
          (nativeWeight M two supported permutation hd positive tau) (tensor (data := nativeData M two supported permutation) g)
          (fun output => output (Identity.equivFin (nativeRoot M two supported permutation).1)) s output).symm
    _ = ∫ initial, nativeWeight M two supported permutation hd positive tau initial * density initial := marked.2
    _ = _ := by
      apply integral_congr_ae
      exact ae_of_all _ fun initial => by
        dsimp only [density, markedTensor]
        split_ifs <;> simp only [mul_zero]

private def rootCoordinates (d : ℕ) :
    MoleculeRootConfiguration d (nativeData M two supported permutation) ≃ᵐ PhasePoint d :=
  chosenRootCoordinates (nativeRoot M two supported permutation)
    (nativeRoot_unique M two supported permutation)

private theorem rootCoordinates_apply {d : ℕ}
    (input : MoleculeRootConfiguration d (nativeData M two supported permutation)) :
    rootCoordinates M two supported permutation d input = input (nativeRoot M two supported permutation) :=
  chosenRootCoordinates_apply _ _ input

private theorem rootCoordinates_preserving (d : ℕ) :
    MeasurePreserving (rootCoordinates M two supported permutation d) volume volume := by
  letI : Unique (RootLine (nativeData M two supported permutation).layers) :=
    { default := nativeRoot M two supported permutation
      uniq := nativeRoot_unique M two supported permutation }
  letI : Fintype (RootLine (nativeData M two supported permutation).layers) := Subtype.fintype _
  have preserving := volume_preserving_funUnique
    (RootLine (nativeData M two supported permutation).layers) (PhasePoint d)
  have fintypeSame : (Unique.fintype : Fintype (RootLine (nativeData M two supported permutation).layers)) =
      Subtype.fintype _ := Subsingleton.elim _ _
  rw [fintypeSame] at preserving
  exact preserving

private def phaseCoordinates (d : ℕ) :
    Configuration d (nativeData M two supported permutation).incidence.lineCount ≃ᵐ
      PhasePoint d × MoleculeNonrootConfiguration d (nativeData M two supported permutation) :=
  (moleculeConfigurationSplitMeasurableEquiv d (nativeData M two supported permutation)
    (MoleculeDataIso.canonicalNormalizedLineLabeling (nativeData M two supported permutation))).trans
      ((rootCoordinates M two supported permutation d).prodCongr (MeasurableEquiv.refl _))

private theorem phaseCoordinates_preserving (d : ℕ) :
    MeasurePreserving (phaseCoordinates M two supported permutation d) volume (volume.prod volume) :=
  ((rootCoordinates_preserving M two supported permutation d).prod (MeasurePreserving.id _)).comp
    (measurePreserving_moleculeConfigurationSplitMeasurableEquiv d (nativeData M two supported permutation)
      (MoleculeDataIso.canonicalNormalizedLineLabeling (nativeData M two supported permutation)))

private theorem phaseCoordinates_root {d : ℕ}
    (initial : Configuration d (nativeData M two supported permutation).incidence.lineCount) :
    (phaseCoordinates M two supported permutation d initial).1 =
      initial (Identity.equivFin (nativeRoot M two supported permutation).1) := by
  change rootCoordinates M two supported permutation d
    ((moleculeConfigurationSplitMeasurableEquiv d (nativeData M two supported permutation)
      (MoleculeDataIso.canonicalNormalizedLineLabeling (nativeData M two supported permutation)) initial).1) = _
  simpa only [rootCoordinates_apply, moleculeConfigurationSplitMeasurableEquiv_apply,
    MoleculeDataIso.canonicalNormalizedLineLabeling_apply, identity_equivFin_val] using
    (splitMoleculeConfiguration_root_apply
      (MoleculeDataIso.canonicalNormalizedLineLabeling (nativeData M two supported permutation))
      initial (nativeRoot M two supported permutation))

private theorem phaseCoordinates_symm {d : ℕ} (phase : PhasePoint d)
    (nonroot : MoleculeNonrootConfiguration d (nativeData M two supported permutation)) :
    (phaseCoordinates M two supported permutation d).symm (phase, nonroot) =
      assembleMoleculeConfiguration (MoleculeDataIso.canonicalNormalizedLineLabeling
        (nativeData M two supported permutation)) ((fun _ => phase), nonroot) := by
  exact moleculeConfigurationSplitMeasurableEquiv_symm_apply _ _ _ _

private theorem phase_set_marginal {X Y Z : Type*} [MeasureSpace X] [MeasureSpace Y] [MeasureSpace Z]
    [SigmaFinite (volume : Measure X)] [SigmaFinite (volume : Measure Y)]
    (chart : Z ≃ᵐ X × Y) (preserving : MeasurePreserving chart volume (volume.prod volume))
    (F : Z → ℝ) (inputL1 : Integrable F volume) (s : Set X) (measurable : MeasurableSet s) :
    (∫ x in s, ∫ y, F (chart.symm (x, y))) =
      ∫ z, if (chart z).1 ∈ s then F z else 0 := by
  let marked := (fun z => (chart z).1) ⁻¹' s
  have markedMeasurable : MeasurableSet marked := measurable.preimage (measurable_fst.comp chart.measurable)
  have joint : Integrable (fun point : X × Y => marked.indicator F (chart.symm point)) (volume.prod volume) :=
    (preserving.symm chart).integrable_comp_of_integrable (inputL1.indicator markedMeasurable)
  have pointwise (point : X × Y) : marked.indicator F (chart.symm point) =
      s.indicator (fun x => F (chart.symm (x, point.2))) point.1 := by
    simp only [Set.indicator, marked, Set.mem_preimage, MeasurableEquiv.apply_symm_apply]
  have law := (integral_integral (f := fun x y => marked.indicator F (chart.symm (x, y))) joint).trans
    ((preserving.symm chart).integral_comp chart.symm.measurableEmbedding (marked.indicator F))
  simp only [pointwise, integral_integral_indicator _ measurable] at law
  exact law

private def presentedTensorRow {Q : Finset ℕ}
    {marked : Definition514MarkedExactFAtRoot parameters ell Q} {two : 2 ≤ parameters.Lambda}
    (presented : ActualMarkedScalarPresentation marked two)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (tau : PositiveLayerWidth) (g : PhasePoint d → ℝ) (phase : PhasePoint d) : ℝ :=
  let split := actualRealizedPairSplit two presented.pair
  let roots := actualRealizedPairSplit_hasPaperRoots two presented.pair
  associatedIntegralEpsilonFactor d presented.markedNone.molecule.1.data epsilon *
    ∫ nonroot : MoleculeNonrootConfiguration d presented.markedNone.molecule.1.data,
      markedActualNativeLocalOperator split presented.small presented.markedNone.previousLabels
        roots hd positive tau none
        (fun initial => ∏ line : presented.markedNone.molecule.1.data.incidence.Line, g (initial line.val))
        (assembleMoleculeConfiguration
          (MoleculeDataIso.canonicalNormalizedLineLabeling presented.markedNone.molecule.1.data)
          ((fun _ => phase), nonroot))

private theorem tensorRow_formula {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ}
    (positive : 0 < epsilon) (tau : PositiveLayerWidth) (g : PhasePoint d → ℝ) (phase : PhasePoint d) :
    actualSingleOrbitTensorRow M two supported permutation hd positive tau g phase =
      associatedIntegralEpsilonFactor d (nativeData M two supported permutation) epsilon *
        ∫ nonroot : MoleculeNonrootConfiguration d (nativeData M two supported permutation),
          nativeOperator M two supported permutation hd positive tau (tensor (data := nativeData M two supported permutation) g)
            ((phaseCoordinates M two supported permutation d).symm (phase, nonroot)) := by
  have presented : actualSingleOrbitTensorRow M two supported permutation hd positive tau g phase =
      presentedTensorRow (presentation M two supported permutation) hd positive tau g phase := by
    unfold actualSingleOrbitTensorRow
    conv_lhs =>
      arg 1
      change presentation M two supported permutation
    generalize presentation M two supported permutation = p
    rfl
  rw [presented]
  simp only [phaseCoordinates_symm]
  rfl

private theorem orbit_nativeJoint_pairing {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ}
    (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (schedule : (nativeData M two supported permutation).incidence.Definition73AtomLinearization)
    (presentations : (nativeData M two supported permutation).incidence.Definition73AtomBranchPresentationFamily)
    (g : PhasePoint d → ℝ) (gIntegrable : Integrable g volume)
    (s : Set (PhasePoint d)) (hs : MeasurableSet s) :
    (∫ phase in s, actualSingleOrbitTensorRow M two supported permutation hd positive tau g phase) =
      associatedIntegralEpsilonFactor d (nativeData M two supported permutation) epsilon *
        ∫ state, nativeJointTest M two supported permutation hd positive tau g s state
          ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon := by
  haveI : SigmaFinite (volume : Measure (PhasePoint d)) := by
    change SigmaFinite ((volume : Measure (Position d)).prod (volume : Measure (Velocity d)))
    infer_instance
  haveI : SigmaFinite (volume : Measure (MoleculeNonrootConfiguration d (nativeData M two supported permutation))) :=
    Measure.pi.sigmaFinite _
  have operator := nativeOperator_root_pairing M two supported permutation hd positive tau g gIntegrable s hs
  have source := nativeJoint_signed_readback M two supported permutation hd positive tau
    schedule presentations g gIntegrable s hs
  calc
    _ = ∫ phase in s, associatedIntegralEpsilonFactor d (nativeData M two supported permutation) epsilon *
        ∫ nonroot, nativeOperator M two supported permutation hd positive tau (tensor (data := nativeData M two supported permutation) g)
          ((phaseCoordinates M two supported permutation d).symm (phase, nonroot)) :=
      integral_congr_ae (ae_of_all _ (tensorRow_formula M two supported permutation hd positive tau g))
    _ = associatedIntegralEpsilonFactor d (nativeData M two supported permutation) epsilon *
        ∫ output, if (phaseCoordinates M two supported permutation d output).1 ∈ s then
          nativeOperator M two supported permutation hd positive tau (tensor (data := nativeData M two supported permutation) g) output else 0 := by
      rw [integral_const_mul]
      exact congrArg (fun value : ℝ => associatedIntegralEpsilonFactor d (nativeData M two supported permutation) epsilon * value)
        (phase_set_marginal (phaseCoordinates M two supported permutation d)
          (phaseCoordinates_preserving M two supported permutation d)
          (nativeOperator M two supported permutation hd positive tau (tensor (data := nativeData M two supported permutation) g)) operator.1 s hs)
    _ = associatedIntegralEpsilonFactor d (nativeData M two supported permutation) epsilon *
        ∫ initial, markedTensor M two supported permutation hd positive tau g s initial := by
      simp only [phaseCoordinates_root]
      exact congrArg (fun value : ℝ => associatedIntegralEpsilonFactor d (nativeData M two supported permutation) epsilon * value) operator.2
    _ = _ := congrArg (fun value : ℝ => associatedIntegralEpsilonFactor d (nativeData M two supported permutation) epsilon * value) source.2.2.symm

/-- The original complete physical input, read at every original bottom
end with the paper's positive spatial shear. -/
def actualMixedOrbitPhysicalInitial {d : ℕ} (tau : PositiveLayerWidth)
    (state : Definition73AllEdgeRealAssociatedVariables d M.1.data.incidence) :
    Configuration d M.1.data.incidence.lineCount :=
  definition73BottomEndToNormalizedConfigurationMeasurableEquiv
    M.1.wellFormed.lineEndWellFormed Identity.equivFin d
      ((definition73BottomClockOriginMeasurableEquiv (((ell : ℝ) - 1) * (tau.1 : ℝ))).symm
        (definition73BottomEndPhaseRestriction state.1))

/-- The complete actual sign/BODY/ordered-contact/AL-prime mask of this
original permutation slot. The none-isomorphism has target-to-source
configuration direction, so its inverse reads the actual native input. -/
def actualMixedOrbitMask {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (tau : PositiveLayerWidth)
    (state : Definition73AllEdgeRealAssociatedVariables d M.1.data.incidence) : ℝ :=
  nativeWeight M two supported permutation hd positive tau
    (((dataIso M two supported permutation).configurationEquiv d).symm
      (actualMixedOrbitPhysicalInitial M tau state))

/-- The whole signed input tested at the same original physical root.
The strict domain remains inside the literal original section14InputQ. -/
def actualMixedOrbitRootJointTest {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (tau : PositiveLayerWidth) (g : PhasePoint d → ℝ) (s : Set (PhasePoint d))
    (state : Definition73AllEdgeRealAssociatedVariables d M.1.data.incidence) : ℝ :=
  if Kinetic.freeTransport ((ell : ℝ) * (tau.1 : ℝ))
      (state.1 (M.1.wellFormed.lineEndWellFormed.topEndOf (sourceRoot M).1).1) ∈ s then
    actualMixedOrbitMask M two supported permutation hd positive tau state *
      M.1.data.section14InputQ tau g state
  else 0

private theorem physicalInitial_eq_raw {d : ℕ} (tau : PositiveLayerWidth)
    (state : Definition73AllEdgeRealAssociatedVariables d M.1.data.incidence) :
    actualMixedOrbitPhysicalInitial M tau state =
      rawBottomCoordinates M.1.wellFormed.lineEndWellFormed d
        (((ell : ℝ) - 1) * (tau.1 : ℝ)) (definition73BottomEndPhaseRestriction state.1) := rfl

private theorem physicalInitial_transport {d : ℕ} (tau : PositiveLayerWidth)
    (state : Definition73AllEdgeRealAssociatedVariables d M.1.data.incidence) :
    (dataIso M two supported permutation).configurationEquiv d
      (bottomCoordinates M two supported permutation d tau
        (definition73BottomEndPhaseRestriction
          (((dataIso M two supported permutation).incidenceIso.definition73RealStateMeasurableEquiv d state).1))) =
      actualMixedOrbitPhysicalInitial M tau state := by
  rw [bottomCoordinates_eq_raw, physicalInitial_eq_raw]
  exact raw_bottomCoordinates_transport (source := M.1.data)
    (target := nativeData M two supported permutation) (d := d)
    (dataIso M two supported permutation) M.1.wellFormed.lineEndWellFormed
    (nativeEnds M two supported permutation) (((ell : ℝ) - 1) * (tau.1 : ℝ)) state

private theorem rootPhase_transport {d : ℕ}
    (state : Definition73AllEdgeRealAssociatedVariables d M.1.data.incidence) :
    ((dataIso M two supported permutation).incidenceIso.definition73RealStateMeasurableEquiv d state).1
        ((nativeEnds M two supported permutation).topEndOf
          (nativeRoot M two supported permutation).1).1 =
      state.1 (M.1.wellFormed.lineEndWellFormed.topEndOf (sourceRoot M).1).1 :=
  raw_line_top_phase_of_eq (source := M.1.data.incidence)
    (target := (nativeData M two supported permutation).incidence) (d := d)
    (dataIso M two supported permutation).incidenceIso
    M.1.wellFormed.lineEndWellFormed
    (nativeEnds M two supported permutation)
    (sourceRoot M).1 (nativeRoot M two supported permutation).1
    (nativeRoot_line M two supported permutation) state

private theorem jointTest_transport {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ}
    (positive : 0 < epsilon) (tau : PositiveLayerWidth) (g : PhasePoint d → ℝ) (s : Set (PhasePoint d))
    (state : Definition73AllEdgeRealAssociatedVariables d M.1.data.incidence) :
    nativeJointTest M two supported permutation hd positive tau g s
        ((dataIso M two supported permutation).incidenceIso.definition73RealStateMeasurableEquiv d state) =
      actualMixedOrbitRootJointTest M two supported permutation hd positive tau g s state := by
  have inputRead := physicalInitial_transport M two supported permutation tau state
  have inverseRead := congrArg ((dataIso M two supported permutation).configurationEquiv d).symm inputRead
  rw [Equiv.symm_apply_apply] at inverseRead
  unfold nativeJointTest nativeRootPhase actualMixedOrbitRootJointTest actualMixedOrbitMask
  rw [rootPhase_transport, inverseRead, (dataIso M two supported permutation).section14InputQ_map]

/-- The actual original permutation row has a genuine masked regular-joint
root-set readback. Its test is jointly L1 from the original signed input.
Every genuine original schedule/presentation may be used: the actual raw
joint transport, not a presumed flow identity, compares their full states.
The epsilon prefactor remains outside; the mask contains the sign once. -/
theorem actualMixedOrbit_maskedJoint_readback {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ}
    (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (schedule : M.1.data.incidence.Definition73AtomLinearization)
    (presentations : M.1.data.incidence.Definition73AtomBranchPresentationFamily)
    (g : PhasePoint d → ℝ) (_gMeasurable : Measurable g) (gIntegrable : Integrable g volume)
    (s : Set (PhasePoint d)) (hs : MeasurableSet s) :
    Integrable (actualMixedOrbitRootJointTest M two supported permutation hd positive tau g s)
        (schedule.definition73ScheduledRegularJointMeasure presentations epsilon) ∧
      (∫ phase in s, actualSingleOrbitTensorRow M two supported permutation hd positive tau g phase ∂volume) =
        associatedIntegralEpsilonFactor d M.1.data epsilon *
          ∫ state, actualMixedOrbitRootJointTest M two supported permutation hd positive tau g s state
            ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon := by
  let targetSchedule := (nativeM M two supported permutation).molecule.wellFormed.parentAcyclic.definition73AtomLinearization
  let targetPresentations := (nativeM M two supported permutation).molecule.wellFormed.definition73AtomBranchPresentationFamily
  let chart := (dataIso M two supported permutation).incidenceIso.definition73RealStateMeasurableEquiv d
  let source := schedule.definition73ScheduledRegularJointMeasure (d := d) presentations epsilon
  let target := targetSchedule.definition73ScheduledRegularJointMeasure (d := d) targetPresentations epsilon
  let F := nativeJointTest M two supported permutation hd positive tau g s
  have measureRead : source.map chart = target :=
    (dataIso M two supported permutation).incidenceIso.definition73ScheduledRegularJointMeasure_map_realStateMeasurableEquiv_eq
      M.1.wellFormed.linePathWellFormed schedule targetSchedule presentations targetPresentations epsilon
  have targetL1 := nativeJointTest_integrable M two supported permutation hd positive tau
    targetSchedule targetPresentations g gIntegrable s hs
  have mappedL1 : Integrable F (source.map chart) := by
    rw [measureRead]
    exact targetL1
  have sourceL1 := mappedL1.comp_measurable chart.measurable
  have sourceL1' : Integrable (actualMixedOrbitRootJointTest M two supported permutation hd positive tau g s) source :=
    sourceL1.congr (ae_of_all _ (jointTest_transport M two supported permutation hd positive tau g s))
  refine ⟨sourceL1', ?_⟩
  have integralRead : (∫ state, F state ∂target) =
      ∫ state, actualMixedOrbitRootJointTest M two supported permutation hd positive tau g s state ∂source := by
    rw [← measureRead, integral_map_equiv]
    exact integral_congr_ae (ae_of_all _ (jointTest_transport M two supported permutation hd positive tau g s))
  have pairing := orbit_nativeJoint_pairing M two supported permutation hd positive tau
    targetSchedule targetPresentations g gIntegrable s hs
  rw [(dataIso M two supported permutation).associatedIntegralEpsilonFactor_eq d epsilon] at pairing
  exact pairing.trans (congrArg (fun value : ℝ => associatedIntegralEpsilonFactor d M.1.data epsilon * value) integralRead)

end
end Boltzmann.Main.Section14ActualMixedMaskedJointReadback
