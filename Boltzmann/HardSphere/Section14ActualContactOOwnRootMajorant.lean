module

public import Boltzmann.HardSphere.Section14ActualContactOClassSumMajorant
public import Boltzmann.Molecule.Section14ErrorRootVolume
public import Boltzmann.Molecule.Section14RootBoundaryBackward
public import Boltzmann.Molecule.Section14RootBoundaryIso
public import Boltzmann.Molecule.MixedFixedRootCompositionTopFixedLaw

/-!
# Forward qualified-contact domination at the same physical root

The original full one-root class and ordered original edge pair determine
one O-insertion data object. A nonempty qualified event supplies its genuine
well-formedness and error-generation certificate once, independently of the
root phase and the later contact query. At every complete top tuple the
source backward law is zero or its actual contact state's Dirac mass.
Forward insertion supplies an expanded regular state with the same tops,
all bottoms, whole strict domain and physical clock. Integrating the genuine
coefficient-one complementary top chart retains the same fixed root.

The original rooted isomorphism transports the complete error kernel at
every root. Only root classes and ordered edge pairs enter the existing
preimage count. The common nonnegative majorant cancels the original q!
once; no native mask or tensor is made orbit-constant. The bound allows
infinity and contains no numerical rate, L1 premise or residual factor two.

Consumer: the same covered complete native recursion's own-root residual
estimate, which pays its separate absolute residual factor two once.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section14ActualContactOOwnRootMajorant

open Classical MeasureTheory ProbabilityTheory Boltzmann.Molecule
open RetainedFixedTopDisintegration RegularJointBackwardAssembly BackwardRawTopReadback
open Section14BackwardFixedPoint MixedFixedRootCompositionTopFixed FixedTopIsoVolume
open scoped BigOperators NNReal ENNReal InnerProductSpace ProbabilityTheory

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

private theorem originalConnected {parameters : Definition57Parameters} {ell : ℕ}
    (pair : Pair parameters ell) :
    ∀ line, definition57ExactComponentOfLine (original pair)
      ((original pair).section14RootLine (originalRoot pair)) =
        definition57ExactComponentOfLine (original pair) line := by
  intro line
  obtain ⟨other, otherRoot, read⟩ := (Quotient.out pair.1).2.1.2.2.2.1
    (definition57ExactComponentOfLine (original pair) line)
  have same := (originalRoot pair).1.unique otherRoot
    ((original pair).section14RootLine_isRoot (originalRoot pair))
  simpa only [same] using read

private abbrev supported {parameters : Definition57Parameters} {ell : ℕ}
    (pair : Pair parameters ell) : Prop :=
  (original pair).data.IsFull ∧ (original pair).data.incidence.linkCount = 0

private def contactEvent {parameters : Definition57Parameters} {ell d : ℕ}
    (pair : Pair parameters ell) (epsilon : ℝ) (tau : PositiveLayerWidth) :
    Set (Definition73AllEdgeRealAssociatedVariables d (original pair).data.incidence) :=
  {state | state.2 ∈ definition73RealAssociatedTimeDomain (original pair).data.layers tau ∧
    ∃ query, ActualContactORegularExtensionMajorant.qualifiedContactAt
      (original pair).data (pairEdges pair) epsilon tau state query}

private def rootKernel {d : ℕ} (M : LabeledMolecule)
    (root : MoleculeData.HasUniqueRootLabeledOne M)
    (connected : ∀ line, definition57ExactComponentOfLine M (M.section14RootLine root) =
      definition57ExactComponentOfLine M line)
    (hasAtom : Nonempty M.data.incidence.Atom) (epsilon : ℝ) :=
  section14TopFixedKernel M root connected hasAtom d epsilon

private def rootChart {d : ℕ} (M : LabeledMolecule)
    (root : MoleculeData.HasUniqueRootLabeledOne M)
    (connected : ∀ line, definition57ExactComponentOfLine M (M.section14RootLine root) =
      definition57ExactComponentOfLine M line)
    (hasAtom : Nonempty M.data.incidence.Atom) (tau : PositiveLayerWidth)
    (phase : PhasePoint d) :
    FixedTopPhase d (M.section14RootBoundary root connected hasAtom).data.incidence :=
  fun _ => Kinetic.freeTransport (-((M.data.layers.bounds.ellHi : ℝ) * (tau.1 : ℝ))) phase

private def wholeRootMass {d : ℕ} (M : LabeledMolecule)
    (root : MoleculeData.HasUniqueRootLabeledOne M)
    (connected : ∀ line, definition57ExactComponentOfLine M (M.section14RootLine root) =
      definition57ExactComponentOfLine M line)
    (hasAtom : Nonempty M.data.incidence.Atom)
    (epsilon : ℝ) (tau : PositiveLayerWidth) (g : PhasePoint d → ℝ) (phase : PhasePoint d) : ℝ≥0∞ :=
  ENNReal.ofReal (associatedIntegralEpsilonFactor d M.data epsilon) *
    ∫⁻ state, ENNReal.ofReal |M.data.section14InputQ tau g state|
      ∂rootKernel M root connected hasAtom epsilon (rootChart M root connected hasAtom tau phase)

private def contactWeight {parameters : Definition57Parameters} {ell d : ℕ}
    (pair : Pair parameters ell) (epsilon : ℝ) (tau : PositiveLayerWidth)
    (g : PhasePoint d → ℝ) (phase : PhasePoint d) : ℝ≥0∞ :=
  if supported pair then
    if hasAtom : Nonempty (original pair).data.incidence.Atom then
      if pair.2.1 ≠ pair.2.2 then
        ENNReal.ofReal (associatedIntegralEpsilonFactor d (original pair).data epsilon) *
          ∫⁻ state, (contactEvent pair epsilon tau).indicator
            (fun state => ENNReal.ofReal |(original pair).data.section14InputQ tau g state|) state
            ∂rootKernel (original pair) (originalRoot pair) (originalConnected pair) hasAtom epsilon
              (rootChart (original pair) (originalRoot pair) (originalConnected pair) hasAtom tau phase)
      else 0
    else 0
  else 0

private theorem free_relativePosition {d : ℕ} (first second : PhasePoint d) (query : ℝ) :
    (Kinetic.freeTransport query first).1 - (Kinetic.freeTransport query second).1 =
      first.1 - second.1 + query • (first.2 - second.2) := by
  unfold Kinetic.freeTransport
  module

private theorem freePrecollisional_of_strict {d : ℕ} (epsilon : ℝ) (positive : 0 < epsilon)
    (first second : PhasePoint d) (query : ℝ)
    (incoming : query ∈ definition73IncomingTimes (first.1 - second.1) (first.2 - second.2))
    (radius : ‖first.1 - second.1 + query • (first.2 - second.2)‖ = epsilon) :
    Precollisional epsilon (Kinetic.freeTransport query first) (Kinetic.freeTransport query second) := by
  let normal := epsilon⁻¹ • (first.1 - second.1 + query • (first.2 - second.2))
  refine ⟨normal, ⟨?_, ?_⟩, ?_⟩
  · change (Kinetic.freeTransport query first).1 - (Kinetic.freeTransport query second).1 = epsilon • normal
    rw [free_relativePosition]
    dsimp only [normal]
    rw [smul_smul, mul_inv_cancel₀ positive.ne', one_smul]
  · change ‖normal‖ = 1
    dsimp only [normal]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr positive), radius, inv_mul_cancel₀ positive.ne']
  · change ⟪first.2 - second.2, normal⟫_ℝ ≤ 0
    dsimp only [normal]
    rw [real_inner_smul_right]
    change ⟪first.2 - second.2, first.1 - second.1 + query • (first.2 - second.2)⟫_ℝ < 0 at incoming
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr positive.le) incoming.le

private theorem velocity_ne_of_strict {d : ℕ} (first second : PhasePoint d) (query : ℝ)
    (incoming : query ∈ definition73IncomingTimes (first.1 - second.1) (first.2 - second.2)) :
    velocity first ≠ velocity second := by
  intro equal
  change first.2 = second.2 at equal
  change ⟪first.2 - second.2, first.1 - second.1 + query • (first.2 - second.2)⟫_ℝ < 0 at incoming
  rw [sub_eq_zero.mpr equal, inner_zero_left] at incoming
  exact (lt_irrefl (0 : ℝ)) incoming

private theorem qualified_at_measurable {d : ℕ} (data : MoleculeData)
    (edges : Fin 2 → data.incidence.Edge) (epsilon : ℝ) (tau : PositiveLayerWidth)
    (reader : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0)
    (readerMeasurable : Measurable reader) :
    MeasurableSet {state | ActualContactORegularExtensionMajorant.qualifiedContactAt
      data edges epsilon tau state (reader state)} := by
  have queryMeasurable : Measurable (fun state => (reader state : ℝ)) := readerMeasurable.coe_nnreal_real
  have clockMeasurable (atom : data.incidence.Atom) :
      Measurable (fun state : Definition73AllEdgeRealAssociatedVariables d data.incidence => state.2 atom) :=
    (measurable_pi_apply atom).comp measurable_snd
  have cells : MeasurableSet {state | ∀ i, reader state ∈ definition73EdgeTimeCell state.2 (edges i)} := by
    change MeasurableSet {state : Definition73AllEdgeRealAssociatedVariables d data.incidence | ∀ i,
      (∀ atom, data.incidence.EdgeAtAtomOnSide atom .top (edges i) → state.2 atom < (reader state : ℝ)) ∧
      (∀ atom, data.incidence.EdgeAtAtomOnSide atom .bottom (edges i) → (reader state : ℝ) ≤ state.2 atom)}
    simp only [Set.ofPred_forall, Set.ofPred_and]
    exact MeasurableSet.iInter fun i =>
      (MeasurableSet.iInter fun atom => MeasurableSet.iInter fun _ =>
        measurableSet_lt (clockMeasurable atom) queryMeasurable).inter
      (MeasurableSet.iInter fun atom => MeasurableSet.iInter fun _ =>
        measurableSet_le queryMeasurable (clockMeasurable atom))
  have upper : MeasurableSet {state | ∀ i atom,
      data.incidence.EdgeAtAtomOnSide atom .bottom (edges i) → (reader state : ℝ) < state.2 atom} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun _ => MeasurableSet.iInter fun atom =>
      MeasurableSet.iInter fun _ => measurableSet_lt queryMeasurable (clockMeasurable atom)
  have incoming : MeasurableSet {state : Definition73AllEdgeRealAssociatedVariables d data.incidence |
      (reader state : ℝ) ∈ definition73IncomingTimes
        ((state.1 (edges 0)).1 - (state.1 (edges 1)).1)
        ((state.1 (edges 0)).2 - (state.1 (edges 1)).2)} := by
    change MeasurableSet {state : Definition73AllEdgeRealAssociatedVariables d data.incidence |
      ⟪(state.1 (edges 0)).2 - (state.1 (edges 1)).2,
        (state.1 (edges 0)).1 - (state.1 (edges 1)).1 +
          (reader state : ℝ) • ((state.1 (edges 0)).2 - (state.1 (edges 1)).2)⟫_ℝ < 0}
    apply measurableSet_lt
    · fun_prop
    · exact measurable_const
  have radius : MeasurableSet {state : Definition73AllEdgeRealAssociatedVariables d data.incidence |
      ‖(state.1 (edges 0)).1 - (state.1 (edges 1)).1 +
        (reader state : ℝ) • ((state.1 (edges 0)).2 - (state.1 (edges 1)).2)‖ = epsilon} := by
    apply measurableSet_eq_fun
    · fun_prop
    · exact measurable_const
  exact (((measurableSet_lt measurable_const queryMeasurable).inter
    (measurableSet_lt queryMeasurable measurable_const)).inter (cells.inter (upper.inter (incoming.inter radius))))

private theorem contactEvent_measurable {parameters : Definition57Parameters} {ell d : ℕ}
    (pair : Pair parameters ell) (hd : 2 ≤ d) (epsilon : ℝ) (positive : 0 < epsilon)
    (tau : PositiveLayerWidth) : MeasurableSet (contactEvent pair (d := d) epsilon tau) := by
  obtain ⟨reader, readerMeasurable, readerRead⟩ := exists_measurable_affinePrecollision_time hd positive
  let query := fun state : Definition73AllEdgeRealAssociatedVariables d (original pair).data.incidence =>
    reader (state.1 (pairEdges pair 0), state.1 (pairEdges pair 1))
  have queryMeasurable : Measurable query := readerMeasurable.comp
    (((measurable_pi_apply (pairEdges pair 0)).comp measurable_fst).prodMk
      ((measurable_pi_apply (pairEdges pair 1)).comp measurable_fst))
  have contact : {state : Definition73AllEdgeRealAssociatedVariables d (original pair).data.incidence |
      ∃ time, ActualContactORegularExtensionMajorant.qualifiedContactAt
        (original pair).data (pairEdges pair) epsilon tau state time} =
      {state | ActualContactORegularExtensionMajorant.qualifiedContactAt
        (original pair).data (pairEdges pair) epsilon tau state (query state)} := by
    ext state
    constructor
    · rintro ⟨time, qualified⟩
      have same : query state = time := readerRead _ _ time
        (velocity_ne_of_strict _ _ _ qualified.2.2.2.1)
        (freePrecollisional_of_strict epsilon positive _ _ _ qualified.2.2.2.1 qualified.2.2.2.2)
      change ActualContactORegularExtensionMajorant.qualifiedContactAt
        (original pair).data (pairEdges pair) epsilon tau state (query state)
      rw [same]
      exact qualified
    · exact fun qualified => ⟨query state, qualified⟩
  change MeasurableSet
    ({state : Definition73AllEdgeRealAssociatedVariables d (original pair).data.incidence |
      state.2 ∈ definition73RealAssociatedTimeDomain (original pair).data.layers tau} ∩
      {state | ∃ time, ActualContactORegularExtensionMajorant.qualifiedContactAt
        (original pair).data (pairEdges pair) epsilon tau state time})
  rw [contact]
  exact ((measurableSet_definition73RealAssociatedTimeDomain (original pair).data.layers tau).preimage
    measurable_snd).inter
    (qualified_at_measurable (original pair).data (pairEdges pair) epsilon tau query queryMeasurable)

private def lastAtom (M : LabeledMolecule) (hasAtom : Nonempty M.data.incidence.Atom) :
    M.data.incidence.Atom :=
  M.wellFormed.parentAcyclic.definition73AtomLinearization.atomAt
    ⟨M.data.incidence.atomCount - 1, by
      obtain ⟨atom⟩ := hasAtom
      have positive : 0 < M.data.incidence.atomCount := (Nat.zero_le atom.val.val).trans_lt atom.val.isLt
      omega⟩

private theorem lastAtom_noParent (M : LabeledMolecule) (hasAtom : Nonempty M.data.incidence.Atom) :
    ∀ parent, ¬ M.data.incidence.Parent parent (lastAtom M hasAtom) := by
  intro parent relation
  have earlier := M.wellFormed.parentAcyclic.definition73AtomLinearization.indexOf_lt_of_parent relation
  unfold lastAtom at earlier
  rw [RawIncidence.Definition73AtomLinearization.indexOf_atomAt] at earlier
  have bound := (M.wellFormed.parentAcyclic.definition73AtomLinearization.indexOf parent).isLt
  change M.data.incidence.atomCount - 1 < _ at earlier
  omega

private theorem rootKernel_map {source target : LabeledMolecule}
    (iso : LabeledMoleculeIso source target) (noLinks : source.data.incidence.linkCount = 0)
    (sourceRoot : MoleculeData.HasUniqueRootLabeledOne source)
    (targetRoot : MoleculeData.HasUniqueRootLabeledOne target)
    (sourceConnected : ∀ line, definition57ExactComponentOfLine source (source.section14RootLine sourceRoot) =
      definition57ExactComponentOfLine source line)
    (targetConnected : ∀ line, definition57ExactComponentOfLine target (target.section14RootLine targetRoot) =
      definition57ExactComponentOfLine target line)
    (sourceHasAtom : Nonempty source.data.incidence.Atom)
    (targetHasAtom : Nonempty target.data.incidence.Atom)
    {d : ℕ} {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth) (phase : PhasePoint d) :
    (rootKernel source sourceRoot sourceConnected sourceHasAtom epsilon
      (rootChart source sourceRoot sourceConnected sourceHasAtom tau phase)).map
        (iso.dataIso.incidenceIso.definition73RealStateMeasurableEquiv d) =
      rootKernel target targetRoot targetConnected targetHasAtom epsilon
        (rootChart target targetRoot targetConnected targetHasAtom tau phase) := by
  let B := source.section14RootBoundary sourceRoot sourceConnected sourceHasAtom
  let C := target.section14RootBoundary targetRoot targetConnected targetHasAtom
  let boundaryIso := iso.section14RootBoundary noLinks sourceRoot targetRoot
    sourceConnected targetConnected sourceHasAtom targetHasAtom
  let current := lastAtom B sourceHasAtom
  have sourceNoParent := lastAtom_noParent B sourceHasAtom
  have targetNoParent : ∀ parent, ¬ C.data.incidence.Parent parent
      (boundaryIso.dataIso.incidenceIso.atomEquiv current) := by
    intro parent relation
    obtain ⟨old, rfl⟩ := boundaryIso.dataIso.incidenceIso.atomEquiv.surjective parent
    exact sourceNoParent old ((boundaryIso.dataIso.incidenceIso.parent_iff old current).mp relation)
  let clock := -((source.data.layers.bounds.ellHi : ℝ) * (tau.1 : ℝ))
  have fixedMap : fixedPhaseEquiv boundaryIso.dataIso.incidenceIso d
      (fun _ : FixedTopEdge B.data.incidence => Kinetic.freeTransport clock phase) =
      (fun _ : FixedTopEdge C.data.incidence => Kinetic.freeTransport clock phase) := by
    funext edge
    obtain ⟨old, rfl⟩ := (fixedEdgeEquiv boundaryIso.dataIso.incidenceIso).surjective edge
    exact MeasurableEquiv.piCongrLeft_apply_apply
      (β := fun _ : FixedTopEdge C.data.incidence => PhasePoint d)
      (fixedEdgeEquiv boundaryIso.dataIso.incidenceIso) (fun _ => Kinetic.freeTransport clock phase) old
  have mapped := boundaryIso.section14Canonical_retained_map
    (source.section14RootLine sourceRoot) (source.section14RootLine_isRoot sourceRoot)
    (source.section14RootBoundary_connected sourceRoot sourceConnected sourceHasAtom)
    current sourceNoParent targetNoParent epsilon (fun _ => Kinetic.freeTransport clock phase)
  rw [fixedMap] at mapped
  have sourceLaw := section14TopFixedKernel_eq source sourceRoot sourceConnected sourceHasAtom d positive
    (B.section14CanonicalLastSchedule current sourceNoParent) B.section14CanonicalPresentations
  have targetLaw := section14TopFixedKernel_eq target targetRoot targetConnected targetHasAtom d positive
    (C.section14CanonicalLastSchedule (boundaryIso.dataIso.incidenceIso.atomEquiv current) targetNoParent)
    C.section14CanonicalPresentations
  unfold rootKernel rootChart
  rw [sourceLaw, targetLaw, ← iso.dataIso.ellHi_eq]
  exact mapped

private theorem wholeRootMass_iso {source target : LabeledMolecule}
    (iso : LabeledMoleculeIso source target) (noLinks : source.data.incidence.linkCount = 0)
    (sourceRoot : MoleculeData.HasUniqueRootLabeledOne source)
    (targetRoot : MoleculeData.HasUniqueRootLabeledOne target)
    (sourceConnected : ∀ line, definition57ExactComponentOfLine source (source.section14RootLine sourceRoot) =
      definition57ExactComponentOfLine source line)
    (targetConnected : ∀ line, definition57ExactComponentOfLine target (target.section14RootLine targetRoot) =
      definition57ExactComponentOfLine target line)
    (sourceHasAtom : Nonempty source.data.incidence.Atom)
    (targetHasAtom : Nonempty target.data.incidence.Atom)
    {d : ℕ} {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (g : PhasePoint d → ℝ) (measurableG : Measurable g) (phase : PhasePoint d) :
    wholeRootMass source sourceRoot sourceConnected sourceHasAtom epsilon tau g phase =
      wholeRootMass target targetRoot targetConnected targetHasAtom epsilon tau g phase := by
  have law := rootKernel_map iso noLinks sourceRoot targetRoot sourceConnected targetConnected
    sourceHasAtom targetHasAtom positive tau phase
  have inputMeasurable : Measurable (fun state => ENNReal.ofReal |target.data.section14InputQ tau g state|) :=
    (target.data.section14InputQ_measurable tau g measurableG).abs.ennreal_ofReal
  unfold wholeRootMass
  rw [iso.dataIso.associatedIntegralEpsilonFactor_eq d epsilon, ← law]
  erw [lintegral_map inputMeasurable (iso.dataIso.incidenceIso.definition73RealStateMeasurableEquiv d).measurable]
  congr 1
  apply lintegral_congr
  intro state
  rw [iso.dataIso.section14InputQ_map]

private instance {parameters : Definition57Parameters} {ell : ℕ} : Finite (Pair parameters ell) := by
  letI : Finite (Definition511T parameters ell) := definition511F_finite
  infer_instance

private abbrev livePredicate {parameters : Definition57Parameters} {ell d : ℕ}
    (pair : Pair parameters ell) (epsilon : ℝ) (tau : PositiveLayerWidth) : Prop :=
  supported pair ∧ Nonempty (original pair).data.incidence.Atom ∧
    pair.2.1 ≠ pair.2.2 ∧ (contactEvent pair (d := d) epsilon tau).Nonempty

private abbrev Live (parameters : Definition57Parameters) (ell d : ℕ)
    (epsilon : ℝ) (tau : PositiveLayerWidth) :=
  {pair : Pair parameters ell // livePredicate pair (d := d) epsilon tau}

private theorem contactWeight_zero_of_not_live {parameters : Definition57Parameters} {ell d : ℕ}
    (pair : Pair parameters ell) (epsilon : ℝ) (tau : PositiveLayerWidth)
    (g : PhasePoint d → ℝ) (phase : PhasePoint d)
    (notLive : ¬ livePredicate pair (d := d) epsilon tau) : contactWeight pair epsilon tau g phase = 0 := by
  by_cases support : supported pair
  · by_cases hasAtom : Nonempty (original pair).data.incidence.Atom
    · by_cases different : pair.2.1 ≠ pair.2.2
      · have empty : contactEvent pair (d := d) epsilon tau = ∅ :=
          Set.not_nonempty_iff_eq_empty.mp (fun nonempty => notLive ⟨support, hasAtom, different, nonempty⟩)
        simp only [contactWeight, ite_eq_left support, dite_eq_left hasAtom, ite_eq_left different, empty,
          Set.indicator_empty, lintegral_zero, mul_zero]
      · simp only [contactWeight, ite_eq_left support, dite_eq_left hasAtom, ite_eq_right different]
    · simp only [contactWeight, ite_eq_left support, dite_eq_right hasAtom]
  · simp only [contactWeight, ite_eq_right support]

private theorem originalIsT {parameters : Definition57Parameters} {ell : ℕ}
    {earlier : MoleculeData.Definition320TParameters}
    (agreement : Definition57320ExactTParameterAgreement parameters ell earlier)
    (pair : Pair parameters ell) (support : supported pair) :
    MoleculeData.ExactIsTRepresentative earlier (original pair) :=
  (definition57ExactIsFRepresentative_one_and_noInitialLinks_iff_exactIsTRepresentative
    parameters ell earlier agreement _).mp ⟨(Quotient.out pair.1).2, support.2⟩

private theorem originalSingleLayer {parameters : Definition57Parameters} {ell : ℕ}
    (pair : Pair parameters ell) : (original pair).data.layers.bounds.ellLo =
      (original pair).data.layers.bounds.ellHi :=
  (Quotient.out pair.1).2.1.2.1.1.trans (Quotient.out pair.1).2.1.2.1.2.symm

private structure ContactWitness {parameters : Definition57Parameters} {ell d : ℕ}
    (pair : Pair parameters ell) (epsilon : ℝ) (tau : PositiveLayerWidth) where
  state : Definition73AllEdgeRealAssociatedVariables d (original pair).data.incidence
  domain : state.2 ∈ definition73RealAssociatedTimeDomain (original pair).data.layers tau
  query : ℝ≥0
  qualified : ActualContactORegularExtensionMajorant.qualifiedContactAt
    (original pair).data (pairEdges pair) epsilon tau state query

private theorem witness_nonempty {parameters : Definition57Parameters} {ell d : ℕ}
    {epsilon : ℝ} {tau : PositiveLayerWidth} (pair : Live parameters ell d epsilon tau) :
    Nonempty (ContactWitness (d := d) pair.1 epsilon tau) := by
  obtain ⟨state, domain, query, qualified⟩ := pair.2.2.2.2
  exact ⟨⟨state, domain, query, qualified⟩⟩

private def witness {parameters : Definition57Parameters} {ell d : ℕ}
    {epsilon : ℝ} {tau : PositiveLayerWidth} (pair : Live parameters ell d epsilon tau) :
    ContactWitness (d := d) pair.1 epsilon tau := Classical.choice (witness_nonempty pair)

private theorem edgesDifferent {parameters : Definition57Parameters} {ell d : ℕ}
    {epsilon : ℝ} {tau : PositiveLayerWidth} (pair : Live parameters ell d epsilon tau) :
    pairEdges pair.1 0 ≠ pairEdges pair.1 1 := pair.2.2.2.1

private def expanded {parameters : Definition57Parameters} {ell d : ℕ}
    {epsilon : ℝ} {tau : PositiveLayerWidth} (pair : Live parameters ell d epsilon tau) : LabeledMolecule :=
  ActualContactOInsertion.labeledTarget (original pair.1).data (pairEdges pair.1)
    (original pair.1).wellFormed pair.2.1.2 (originalSingleLayer pair.1) (edgesDifferent pair)
    (witness pair).state.2 (witness pair).query (witness pair).domain.2
    (witness pair).qualified.2.1 (witness pair).qualified.2.2.1 (original pair.1).labels

private def created {parameters : Definition57Parameters} {ell d : ℕ}
    {epsilon : ℝ} {tau : PositiveLayerWidth} (pair : Live parameters ell d epsilon tau) :
    LabeledOCreation (original pair.1) (expanded pair) :=
  ActualContactOInsertion.labeledCreation (original pair.1).data (pairEdges pair.1)
    (original pair.1).wellFormed pair.2.1.1 pair.2.1.2 (originalSingleLayer pair.1) (edgesDifferent pair)
    (witness pair).state.2 (witness pair).query (witness pair).domain.2
    (witness pair).qualified.2.1 (witness pair).qualified.2.2.1 (original pair.1).labels

private def generation {parameters : Definition57Parameters} {ell : ℕ}
    {earlier : MoleculeData.Definition320TParameters}
    (agreement : Definition57320ExactTParameterAgreement parameters ell earlier)
    {d : ℕ} {epsilon : ℝ} {tau : PositiveLayerWidth} (pair : Live parameters ell d epsilon tau) :
    ExactDefinition320TErrorGeneration earlier (expanded pair) :=
  ⟨original pair.1, originalIsT agreement pair.1 pair.2.1, created pair⟩

private def errorImage {parameters : Definition57Parameters} {ell : ℕ}
    {earlier : MoleculeData.Definition320TParameters}
    (agreement : Definition57320ExactTParameterAgreement parameters ell earlier)
    {d : ℕ} {epsilon : ℝ} {tau : PositiveLayerWidth} (pair : Live parameters ell d epsilon tau) :
    ExactDefinition320TError earlier := ExactDefinition320TError.mk (generation agreement pair)

private theorem rootIntegral_eq_complement {d : ℕ} (M : LabeledMolecule)
    (root : MoleculeData.HasUniqueRootLabeledOne M)
    (connected : ∀ line, definition57ExactComponentOfLine M (M.section14RootLine root) =
      definition57ExactComponentOfLine M line)
    (hasAtom : Nonempty M.data.incidence.Atom)
    (schedule : M.data.incidence.Definition73AtomLinearization)
    (presentations : M.data.incidence.Definition73AtomBranchPresentationFamily)
    {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth) (phase : PhasePoint d)
    (F : Definition73AllEdgeRealAssociatedVariables d M.data.incidence → ℝ≥0∞) (measurableF : Measurable F) :
    (∫⁻ state, F state ∂rootKernel M root connected hasAtom epsilon
      (rootChart M root connected hasAtom tau phase)) =
      ∫⁻ other : ComplementTopPhase d (M.section14RootBoundary root connected hasAtom).wellFormed.linePathWellFormed,
        ∫⁻ state, F state ∂backwardRegularStateKernel schedule M.wellFormed.linePathWellFormed
          presentations epsilon
          ((topSplit (M.section14RootBoundary root connected hasAtom).wellFormed.linePathWellFormed).symm
            (rootChart M root connected hasAtom tau phase, other)) := by
  let B := M.section14RootBoundary root connected hasAtom
  let ordered := B.wellFormed.parentAcyclic.definition73AtomLinearization
  let family : B.data.incidence.Definition73AtomBranchPresentationFamily :=
    fun atom => M.section14RootBoundaryPresentationEquiv root connected hasAtom atom (presentations atom)
  unfold rootKernel
  rw [section14TopFixedKernel_eq M root connected hasAtom d positive ordered family,
    lintegral_retainedFixedTopKernel ordered B.wellFormed.linePathWellFormed family epsilon _ measurableF]
  apply lintegral_congr
  intro other
  erw [M.section14RootBoundary_backward_eq root connected hasAtom schedule ordered presentations positive]
  rfl

private theorem deletion_topEnd {source target : MoleculeData}
    (deletion : ODeletion source target) (line : source.incidence.Line) :
    deletion.topEndEquiv (deletion.sourceWellFormed.lineEndWellFormed.topEndOf line) =
      deletion.targetWellFormed.lineEndWellFormed.topEndOf (deletion.lineEquiv line) := by
  have top := deletion.targetWellFormed.lineEndWellFormed.topEndOf_lineOfEdge
    (deletion.topEndEquiv (deletion.sourceWellFormed.lineEndWellFormed.topEndOf line))
  rw [deletion.topEndEquiv_edge, deletion.lineOfEdge_map,
    deletion.sourceWellFormed.lineEndWellFormed.lineOfEdge_topEndOf] at top
  exact top.symm

private theorem extended_input_read {parameters : Definition57Parameters} {ell d : ℕ}
    {epsilon : ℝ} {tau : PositiveLayerWidth} (pair : Live parameters ell d epsilon tau)
    (g : PhasePoint d → ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d (original pair.1).data.incidence)
    (actual : Definition73AllEdgeRealAssociatedVariables d (expanded pair).data.incidence)
    (originalDomain : state.2 ∈ definition73RealAssociatedTimeDomain (original pair.1).data.layers tau)
    (expandedDomain : actual.2 ∈ definition73RealAssociatedTimeDomain (expanded pair).data.layers tau)
    (bottomRead : ∀ bottom : (expanded pair).data.incidence.BottomEnd,
      actual.1 bottom.1 = state.1 ((created pair).creation.bottomEndEquiv bottom).1) :
    (expanded pair).data.section14InputQ tau g actual = (original pair.1).data.section14InputQ tau g state := by
  unfold MoleculeData.section14InputQ
  rw [ite_eq_left expandedDomain, ite_eq_left originalDomain,
    ← (created pair).creation.bottomEndEquiv.prod_comp]
  apply Finset.prod_congr rfl
  intro bottom _
  rw [bottomRead]
  rfl

private theorem backward_contact_majorant {parameters : Definition57Parameters} {ell d : ℕ}
    {epsilon : ℝ} (positive : 0 < epsilon) {tau : PositiveLayerWidth}
    (pair : Live parameters ell d epsilon tau) (g : PhasePoint d → ℝ)
    (top : Definition73LinePhaseConfiguration d (expanded pair).data.incidence) :
    (∫⁻ state, (contactEvent pair.1 epsilon tau).indicator
      (fun state => ENNReal.ofReal |(original pair.1).data.section14InputQ tau g state|) state
      ∂backwardRegularStateKernel
        (original pair.1).wellFormed.parentAcyclic.definition73AtomLinearization
        (original pair.1).wellFormed.linePathWellFormed
        (original pair.1).wellFormed.definition73AtomBranchPresentationFamily epsilon
        (fun line => top ((created pair).creation.lineEquiv.symm line))) ≤
      ∫⁻ state, ENNReal.ofReal |(expanded pair).data.section14InputQ tau g state|
        ∂backwardRegularStateKernel (expanded pair).wellFormed.parentAcyclic.definition73AtomLinearization
          (expanded pair).wellFormed.linePathWellFormed
          (expanded pair).wellFormed.definition73AtomBranchPresentationFamily epsilon top := by
  let source := original pair.1
  let target := expanded pair
  let sourceSchedule := source.wellFormed.parentAcyclic.definition73AtomLinearization
  let sourceFamily := source.wellFormed.definition73AtomBranchPresentationFamily
  let targetSchedule := target.wellFormed.parentAcyclic.definition73AtomLinearization
  let targetFamily := target.wellFormed.definition73AtomBranchPresentationFamily
  let sourceTop := fun line => top ((created pair).creation.lineEquiv.symm line)
  by_cases realized : ∃ state : Definition73AllEdgeRealAssociatedVariables d source.data.incidence,
      originalTopReader source.wellFormed.linePathWellFormed state = sourceTop ∧
        ∀ atom, state ∈ (sourceFamily atom).definition73RegularContactStateSet epsilon
  · obtain ⟨state, tops, regular⟩ := realized
    have sourceLaw := backwardRegularStateKernel_at_contact_state sourceSchedule
      source.wellFormed.linePathWellFormed sourceFamily positive state regular
    rw [tops] at sourceLaw
    by_cases contact : state ∈ contactEvent pair.1 epsilon tau
    · have contactMem : state ∈ contactEvent pair.1 epsilon tau := contact
      obtain ⟨domain, query, qualified⟩ := contact
      have extension := ActualContactORegularState.regular_extension source.data (pairEdges pair.1)
        source.wellFormed pair.2.1.1 pair.2.1.2 (originalSingleLayer pair.1) (edgesDifferent pair)
        state query domain.2 qualified.2.1 qualified.2.2.1 sourceFamily targetFamily epsilon tau regular
        qualified.2.2.2.1 qualified.2.2.2.2 domain qualified.1
      obtain ⟨actual, actualRegular, actualDomain, bottoms, topRead⟩ := extension
      have bottomsFixed : ∀ bottom : target.data.incidence.BottomEnd,
          actual.1 bottom.1 = state.1 ((created pair).creation.bottomEndEquiv bottom).1 := bottoms
      have topsFixed : ∀ edge : target.data.incidence.TopEnd,
          actual.1 edge.1 = state.1 ((created pair).creation.topEndEquiv edge).1 := topRead
      have actualTop : originalTopReader target.wellFormed.linePathWellFormed actual = top := by
        funext line
        change actual.1 (target.wellFormed.lineEndWellFormed.topEndOf line).1 = top line
        rw [topsFixed, deletion_topEnd]
        have read := congrFun tops ((created pair).creation.lineEquiv line)
        change state.1 (source.wellFormed.lineEndWellFormed.topEndOf
          ((created pair).creation.lineEquiv line)).1 =
            top ((created pair).creation.lineEquiv.symm ((created pair).creation.lineEquiv line)) at read
        rw [Equiv.symm_apply_apply] at read
        exact read
      have targetLaw := backwardRegularStateKernel_at_contact_state targetSchedule
        target.wellFormed.linePathWellFormed targetFamily positive actual actualRegular
      rw [actualTop] at targetLaw
      have inputRead := extended_input_read pair g state actual domain actualDomain bottomsFixed
      rw [sourceLaw, targetLaw, lintegral_dirac, lintegral_dirac,
        Set.indicator_of_mem contactMem, inputRead]
    · rw [sourceLaw, lintegral_dirac, Set.indicator_of_notMem contact]
      exact bot_le
  · rw [backwardRegularStateKernel_eq_zero_of_no_contact sourceSchedule
      source.wellFormed.linePathWellFormed sourceFamily positive sourceTop realized, lintegral_zero_measure]
    exact bot_le

private theorem expanded_mass_majorant {parameters : Definition57Parameters} {ell : ℕ}
    {earlier : MoleculeData.Definition320TParameters}
    (agreement : Definition57320ExactTParameterAgreement parameters ell earlier)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) {tau : PositiveLayerWidth}
    (pair : Live parameters ell d epsilon tau) (g : PhasePoint d → ℝ) (measurableG : Measurable g)
    (phase : PhasePoint d) :
    contactWeight pair.1 epsilon tau g phase ≤ wholeRootMass (expanded pair)
      (generation agreement pair).section14_unique_root (generation agreement pair).section14_connected
      (generation agreement pair).section14_data.1 epsilon tau g phase := by
  let source := original pair.1
  let target := expanded pair
  let generation := generation agreement pair
  let S := source.section14RootBoundary (originalRoot pair.1) (originalConnected pair.1) pair.2.2.1
  let E := target.section14RootBoundary generation.section14_unique_root generation.section14_connected
    generation.section14_data.1
  let sourceInput := (contactEvent pair.1 epsilon tau).indicator
    (fun state => ENNReal.ofReal |source.data.section14InputQ tau g state|)
  let targetInput := fun state => ENNReal.ofReal |target.data.section14InputQ tau g state|
  have sourceMeasurable : Measurable sourceInput :=
    (source.data.section14InputQ_measurable tau g measurableG).abs.ennreal_ofReal.indicator
      (contactEvent_measurable pair.1 hd epsilon positive tau)
  have targetMeasurable : Measurable targetInput :=
    (target.data.section14InputQ_measurable tau g measurableG).abs.ennreal_ofReal
  have sourceFormula := rootIntegral_eq_complement source (originalRoot pair.1) (originalConnected pair.1)
    pair.2.2.1 source.wellFormed.parentAcyclic.definition73AtomLinearization
    source.wellFormed.definition73AtomBranchPresentationFamily positive tau phase sourceInput sourceMeasurable
  have targetFormula := rootIntegral_eq_complement target generation.section14_unique_root generation.section14_connected
    generation.section14_data.1 target.wellFormed.parentAcyclic.definition73AtomLinearization
    target.wellFormed.definition73AtomBranchPresentationFamily positive tau phase targetInput targetMeasurable
  let sourceIntegrand := fun other : ComplementTopPhase d S.wellFormed.linePathWellFormed =>
    ∫⁻ state, sourceInput state ∂backwardRegularStateKernel
      source.wellFormed.parentAcyclic.definition73AtomLinearization source.wellFormed.linePathWellFormed
      source.wellFormed.definition73AtomBranchPresentationFamily epsilon
      ((topSplit S.wellFormed.linePathWellFormed).symm
        (rootChart source (originalRoot pair.1) (originalConnected pair.1) pair.2.2.1 tau phase, other))
  have complementChange := (Section14ErrorRootVolume.complementPhases_measurePreserving
    generation pair.2.2.1 d).lintegral_comp_emb
      (Section14ErrorRootVolume.complementPhases generation pair.2.2.1 d).measurableEmbedding sourceIntegrand
  have epsilonRead : associatedIntegralEpsilonFactor d source.data epsilon =
      associatedIntegralEpsilonFactor d target.data epsilon := rfl
  simp only [contactWeight, ite_eq_left pair.2.1, dite_eq_left pair.2.2.1, ite_eq_left pair.2.2.2.1]
  unfold wholeRootMass
  rw [epsilonRead, sourceFormula, targetFormula]
  apply mul_le_mul_right
  change (∫⁻ other, sourceIntegrand other) ≤ _
  erw [← complementChange]
  apply lintegral_mono
  intro other
  have topRead := Section14ErrorRootVolume.topSplit_transport generation pair.2.2.1
    (Kinetic.freeTransport (-((source.data.layers.bounds.ellHi : ℝ) * (tau.1 : ℝ))) phase) other
  change sourceIntegrand (Section14ErrorRootVolume.complementPhases generation pair.2.2.1 d other) ≤ _
  dsimp only [sourceIntegrand, rootChart]
  erw [← topRead]
  exact backward_contact_majorant positive pair g _

private def errorGeneration {earlier : MoleculeData.Definition320TParameters}
    (errorClass : ExactDefinition320TError earlier) :
    ExactDefinition320TErrorGeneration earlier (Quotient.out errorClass).1 :=
  Classical.choice (Quotient.out errorClass).2

private def errorMass {earlier : MoleculeData.Definition320TParameters}
    (errorClass : ExactDefinition320TError earlier) {d : ℕ}
    (epsilon : ℝ) (tau : PositiveLayerWidth) (g : PhasePoint d → ℝ) (phase : PhasePoint d) : ℝ≥0∞ :=
  wholeRootMass (Quotient.out errorClass).1 (errorGeneration errorClass).section14_unique_root
    (errorGeneration errorClass).section14_connected (errorGeneration errorClass).section14_data.1
    epsilon tau g phase

private theorem contactWeight_le_errorMass {parameters : Definition57Parameters} {ell : ℕ}
    {earlier : MoleculeData.Definition320TParameters}
    (agreement : Definition57320ExactTParameterAgreement parameters ell earlier)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) {tau : PositiveLayerWidth}
    (pair : Live parameters ell d epsilon tau) (g : PhasePoint d → ℝ) (measurableG : Measurable g)
    (phase : PhasePoint d) :
    contactWeight pair.1 epsilon tau g phase ≤ errorMass (errorImage agreement pair) epsilon tau g phase := by
  have representatives :
      Quotient.mk (representativeSetoid (MoleculeData.ExactIsTErrorRepresentative earlier))
          ⟨expanded pair, ⟨generation agreement pair⟩⟩ =
        Quotient.mk _ (Quotient.out (errorImage agreement pair)) :=
    (Quotient.out_eq (errorImage agreement pair)).symm
  obtain ⟨iso⟩ := (Quotient.exact representatives :
    LabeledMoleculeEquivalent (expanded pair) (Quotient.out (errorImage agreement pair)).1)
  have sameMass := wholeRootMass_iso iso (generation agreement pair).section14_data.2.1
    (generation agreement pair).section14_unique_root
    (errorGeneration (errorImage agreement pair)).section14_unique_root
    (generation agreement pair).section14_connected
    (errorGeneration (errorImage agreement pair)).section14_connected
    (generation agreement pair).section14_data.1
    (errorGeneration (errorImage agreement pair)).section14_data.1 positive tau g measurableG phase
  exact (expanded_mass_majorant agreement hd positive pair g measurableG phase).trans_eq sameMass

private theorem image_creates {parameters : Definition57Parameters} {ell : ℕ}
    {earlier : MoleculeData.Definition320TParameters}
    (agreement : Definition57320ExactTParameterAgreement parameters ell earlier)
    {d : ℕ} {epsilon : ℝ} {tau : PositiveLayerWidth} (pair : Live parameters ell d epsilon tau) :
    Section14ActualContactOInsertionPreimage.OriginalRootPairCreates
      agreement (errorImage agreement pair) pair.1 :=
  ⟨pair.2.1, expanded pair, created pair, rfl, rfl, rfl⟩

private theorem imageFiber_card_le {parameters : Definition57Parameters} {ell : ℕ}
    {earlier : MoleculeData.Definition320TParameters}
    (agreement : Definition57320ExactTParameterAgreement parameters ell earlier)
    {d : ℕ} (epsilon : ℝ) (tau : PositiveLayerWidth) (errorClass : ExactDefinition320TError earlier) :
    Nat.card {pair : Live parameters ell d epsilon tau // errorImage agreement pair = errorClass} ≤
      2 * (earlier.exactTAtomBound + 1) := by
  let forget : {pair : Live parameters ell d epsilon tau // errorImage agreement pair = errorClass} →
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
        Section14ActualContactOInsertionPreimage.OriginalRootPairCreates agreement errorClass pair} => value.1) same
  exact (Nat.card_le_card_of_injective forget injective).trans
    (Section14ActualContactOInsertionPreimage.originalRootPairFiber_card_le_caps agreement errorClass)

private theorem contactWeight_tsum_live {parameters : Definition57Parameters} {ell d : ℕ}
    (epsilon : ℝ) (tau : PositiveLayerWidth) (g : PhasePoint d → ℝ) (phase : PhasePoint d) :
    (∑' pair : Pair parameters ell, contactWeight pair epsilon tau g phase) =
      ∑' pair : Live parameters ell d epsilon tau, contactWeight pair.1 epsilon tau g phase := by
  symm
  apply tsum_subtype_eq_of_support_subset
    (f := fun pair : Pair parameters ell => contactWeight pair epsilon tau g phase)
    (s := {pair : Pair parameters ell | livePredicate pair (d := d) epsilon tau})
  intro pair nonzero
  by_contra notLive
  exact nonzero (contactWeight_zero_of_not_live pair epsilon tau g phase notLive)

private theorem contact_pair_sum_majorant {parameters : Definition57Parameters} {ell : ℕ}
    {earlier : MoleculeData.Definition320TParameters}
    (agreement : Definition57320ExactTParameterAgreement parameters ell earlier)
    {d : ℕ} (hd : 2 ≤ d) (epsilon : ℝ) (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (g : PhasePoint d → ℝ) (measurableG : Measurable g) (phase : PhasePoint d) :
    (∑' pair : Pair parameters ell, contactWeight pair epsilon tau g phase) ≤
      (2 * (earlier.exactTAtomBound + 1) : ℝ≥0∞) *
        ∑' errorClass : ExactDefinition320TError earlier, errorMass errorClass epsilon tau g phase := by
  rw [contactWeight_tsum_live]
  calc
    _ ≤ ∑' pair : Live parameters ell d epsilon tau,
        errorMass (errorImage agreement pair) epsilon tau g phase :=
      ENNReal.tsum_le_tsum (fun pair => contactWeight_le_errorMass agreement hd positive pair g measurableG phase)
    _ = ∑' errorClass : ExactDefinition320TError earlier,
        ∑' pair : {pair : Live parameters ell d epsilon tau // errorImage agreement pair = errorClass},
          errorMass (errorImage agreement pair.1) epsilon tau g phase :=
      (ENNReal.tsum_fiberwise (fun pair => errorMass (errorImage agreement pair) epsilon tau g phase)
        (errorImage agreement)).symm
    _ ≤ ∑' errorClass : ExactDefinition320TError earlier,
        (2 * (earlier.exactTAtomBound + 1) : ℝ≥0∞) * errorMass errorClass epsilon tau g phase := by
      apply ENNReal.tsum_le_tsum
      intro errorClass
      letI := Fintype.ofFinite {pair : Live parameters ell d epsilon tau // errorImage agreement pair = errorClass}
      have constant :
          (∑' pair : {pair : Live parameters ell d epsilon tau // errorImage agreement pair = errorClass},
            errorMass (errorImage agreement pair.1) epsilon tau g phase) =
          (Nat.card {pair : Live parameters ell d epsilon tau // errorImage agreement pair = errorClass} : ℝ≥0∞) *
            errorMass errorClass epsilon tau g phase := by
        calc
          _ = ∑' _ : {pair : Live parameters ell d epsilon tau // errorImage agreement pair = errorClass},
              errorMass errorClass epsilon tau g phase := tsum_congr fun pair => by rw [pair.2]
          _ = _ := by
            simp only [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]
      rw [constant]
      have coefficient :
          (Nat.card {pair : Live parameters ell d epsilon tau // errorImage agreement pair = errorClass} : ℝ≥0∞) ≤
            (2 * (earlier.exactTAtomBound + 1) : ℝ≥0∞) := by
        exact_mod_cast imageFiber_card_le agreement (d := d) epsilon tau errorClass
      exact mul_le_mul_left coefficient _
    _ = _ := ENNReal.tsum_mul_left

private theorem original_nonroot_count {parameters : Definition57Parameters} {ell : ℕ}
    (cls : Definition511T parameters ell) : (Quotient.out cls).1.data.layers.nonrootLineNumber =
      definition537Definition511FParticleCount cls - 1 := by
  have count : definition537Definition511FParticleCount cls =
      (Quotient.out cls).1.data.incidence.particleLineNumber := by
    calc
      _ = definition537Definition511FParticleCount (definition511FClass parameters ell 1 (Quotient.out cls)) :=
        congrArg definition537Definition511FParticleCount (Quotient.out_eq cls).symm
      _ = _ := definition537Definition511FParticleCount_mk _
  rw [count]
  exact nonrootLineNumber_eq_particleLineNumber_sub_of_rootLabelSet_eq_Icc
    (Quotient.out cls).1 1 (Quotient.out cls).2.1.2.2.1

/-- The original positive-atom contact-pair sum at EVERY physical root.
Each row uses the true root-boundary kernel, strict original contact event,
whole original Q and one epsilon factor. Only its common nonnegative pair
majorant is repeated over the original nonroot orbit and divided by q!. -/
def contactOwnRootOrbitPairSum (parameters : Definition57Parameters) (ell : ℕ) {d : ℕ}
    (epsilon : ℝ) (tau : PositiveLayerWidth) (g : PhasePoint d → ℝ) (phase : PhasePoint d) : ℝ≥0∞ :=
  ∑' cls : Definition511T parameters ell,
    (∑ _ : NonrootLinePermutation (Quotient.out cls).1,
      ∑' edges : (Quotient.out cls).1.data.incidence.Edge × (Quotient.out cls).1.data.incidence.Edge,
        contactWeight ⟨cls, edges⟩ epsilon tau g phase) /
      ((definition537Definition511FParticleCount cls - 1).factorial : ℝ≥0∞)

/-- The complete original error-class own-root whole-Q mass sum. Each
error representative supplies its genuine connected unique root and the
same physical FT(-ellHi*tau) chart; no joint-AE restriction is used. -/
def errorOwnRootWholeQClassSum (earlier : MoleculeData.Definition320TParameters) {d : ℕ}
    (epsilon : ℝ) (tau : PositiveLayerWidth) (g : PhasePoint d → ℝ) (phase : PhasePoint d) : ℝ≥0∞ :=
  ∑' errorClass : ExactDefinition320TError earlier, errorMass errorClass epsilon tau g phase

private theorem contactOwnRootOrbitPairSum_eq_pair_sum
    (parameters : Definition57Parameters) (ell : ℕ) {d : ℕ}
    (epsilon : ℝ) (tau : PositiveLayerWidth) (g : PhasePoint d → ℝ) (phase : PhasePoint d) :
    contactOwnRootOrbitPairSum parameters ell epsilon tau g phase =
      ∑' pair : Pair parameters ell, contactWeight pair epsilon tau g phase := by
  unfold contactOwnRootOrbitPairSum
  rw [ENNReal.tsum_sigma']
  apply tsum_congr
  intro cls
  rw [Finset.sum_const, Finset.card_univ, NonrootLinePermutation.card,
    original_nonroot_count, nsmul_eq_mul, mul_comm]
  exact ENNReal.mul_div_cancel_right
    (by exact_mod_cast Nat.factorial_ne_zero (definition537Definition511FParticleCount cls - 1))
    (ENNReal.natCast_ne_top _)

/-- Forward insertion and the actual original root-pair preimage count
bound the positive contact sum at every physical root, including when the
error sum is infinite. The separate residual factor two is not paid here. -/
theorem contactOwnRootOrbitPairSum_le_errorOwnRootWholeQClassSum
    {parameters : Definition57Parameters} {ell : ℕ}
    {earlier : MoleculeData.Definition320TParameters}
    (agreement : Definition57320ExactTParameterAgreement parameters ell earlier)
    {d : ℕ} (hd : 2 ≤ d) (epsilon : ℝ) (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (g : PhasePoint d → ℝ) (measurableG : Measurable g) :
    ∀ phase : PhasePoint d,
      contactOwnRootOrbitPairSum parameters ell epsilon tau g phase ≤
        (2 * (earlier.exactTAtomBound + 1) : ℝ≥0∞) *
          errorOwnRootWholeQClassSum earlier epsilon tau g phase := by
  intro phase
  rw [contactOwnRootOrbitPairSum_eq_pair_sum]
  exact contact_pair_sum_majorant agreement hd epsilon positive tau g measurableG phase

end
end Boltzmann.HardSphere.Section14ActualContactOOwnRootMajorant
