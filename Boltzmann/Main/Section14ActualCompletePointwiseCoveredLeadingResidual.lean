module

public import Boltzmann.Main.Section14ActualCompletePointwiseCoveredNativeRecursion
public import Boltzmann.HardSphere.Section14ActualContactOOwnRootMajorant
public import Boltzmann.Molecule.Section14PhysicalPrefactor
public import Boltzmann.Molecule.Section14CanonicalInputTransport

/-!
# The actual covered leading residual at every physical root

The corrected source and the signed paper input use the same original
root-boundary kernel. A finite residual integral gives its genuine L1;
if the two original inputs are not L1, both Bochner integrals are zero.
No whole-phase AE statement is restricted to a root fiber. The literal
statewise cover gives the original qualified-contact pair sum. Only that
nonnegative common majorant cancels q!; the native slot masks stay distinct.
The separate residual factor two multiplies the proved insertion count
2(B+1), with the original whole Q and one epsilon factor retained.

Consumer: the covered complete G's leading own-root error budget, before
the original error-Q rate estimates. The bound allows infinity.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Main.Section14ActualCompletePointwiseCoveredLeadingResidual

open Classical MeasureTheory ProbabilityTheory Boltzmann.Molecule Boltzmann.HardSphere
open Section14ActualCompletePointwiseCoveredNativeRecursion Section14ActualLeadingFullSourceBridge
open Boltzmann.Estimates.Section14ActualFNativePaperStep
open RetainedFixedTopDisintegration FixedTopIsoVolume MixedFixedRootCompositionTopFixed
open scoped NNReal ENNReal BigOperators InnerProductSpace ProbabilityTheory

noncomputable section

private theorem integral_diff_abs_le {X : Type*} [MeasurableSpace X]
    (mu : Measure X) (F S : X → ℝ) (measurableF : Measurable F) (measurableS : Measurable S) :
    ENNReal.ofReal |(∫ x, F x ∂mu) - ∫ x, S x ∂mu| ≤
      ∫⁻ x, ENNReal.ofReal |F x - S x| ∂mu := by
  let D := fun x => F x - S x
  let T := ∫⁻ x, ENNReal.ofReal |D x| ∂mu
  by_cases infinite : T = ⊤
  · change _ ≤ T
    rw [infinite]
    exact le_top
  · have finite : T < ⊤ := lt_top_iff_ne_top.mpr infinite
    have differenceL1 : Integrable D mu :=
      ⟨(measurableF.sub measurableS).aestronglyMeasurable,
        (hasFiniteIntegral_iff_norm (μ := mu) D).mpr
          (by simpa only [Real.norm_eq_abs] using finite)⟩
    by_cases referenceL1 : Integrable S mu
    · have inputL1 : Integrable F mu := (differenceL1.add referenceL1).congr
        (Filter.Eventually.of_forall (fun x => by
          change (F x - S x) + S x = F x
          ring))
      change _ ≤ T
      calc
        _ = ENNReal.ofReal |∫ x, D x ∂mu| := by
          dsimp only [D]
          rw [integral_sub inputL1 referenceL1]
        _ ≤ T := by
          simpa only [Real.enorm_eq_ofReal_abs] using enorm_integral_le_lintegral_enorm D
    · have inputNotL1 : ¬ Integrable F mu := by
        intro inputL1
        apply referenceL1
        exact (inputL1.sub differenceL1).congr
          (Filter.Eventually.of_forall (fun x => by
            change F x - (F x - S x) = S x
            ring))
      rw [integral_undef inputNotL1, integral_undef referenceL1]
      simp only [sub_self, abs_zero, ENNReal.ofReal_zero]
      exact bot_le

private def signedTerm {d : ℕ} (M : LabeledMolecule)
    (schedule : M.data.incidence.Definition73AtomLinearization)
    (family : M.data.incidence.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) (tau : PositiveLayerWidth) (g : PhasePoint d → ℝ) (root : PhasePoint d) : ℝ :=
  (-1 : ℝ) ^ M.data.incidence.overlapAtoms.card *
    definition73AssociatedEpsilonFactor d M.data.incidence epsilon *
    ∫ state, M.data.section14InputQ tau g state
      ∂retainedFixedTopKernel schedule M.wellFormed.linePathWellFormed family epsilon (fun _ => root)

private theorem signedTerm_choices {d : ℕ} (M : LabeledMolecule)
    (first second : M.data.incidence.Definition73AtomLinearization)
    (firstFamily secondFamily : M.data.incidence.Definition73AtomBranchPresentationFamily)
    {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (g : PhasePoint d → ℝ) (root : PhasePoint d) :
    signedTerm M first firstFamily epsilon tau g root =
      signedTerm M second secondFamily epsilon tau g root := by
  unfold signedTerm
  rw [retainedFixedTopKernel_eq_of_choices first second M.wellFormed.linePathWellFormed
    firstFamily secondFamily positive]

private def regularValue {d : ℕ} (M : LabeledMolecule)
    (epsilon : ℝ) (tau : PositiveLayerWidth) (g : PhasePoint d → ℝ) (root : PhasePoint d) : ℝ :=
  signedTerm M M.wellFormed.parentAcyclic.definition73AtomLinearization
    M.section14CanonicalPresentations epsilon tau g root

private theorem atomPositive (raw : RawIncidence) (hasAtom : Nonempty raw.Atom) :
    0 < raw.atomCount := by
  obtain ⟨atom⟩ := hasAtom
  exact (Nat.zero_le atom.val.val).trans_lt atom.val.isLt

private def lastAtom (M : LabeledMolecule) (hasAtom : Nonempty M.data.incidence.Atom) :
    M.data.incidence.Atom :=
  M.wellFormed.parentAcyclic.definition73AtomLinearization.atomAt
    ⟨M.data.incidence.atomCount - 1, by have := atomPositive M.data.incidence hasAtom; omega⟩

private theorem lastAtom_noParent (M : LabeledMolecule)
    (hasAtom : Nonempty M.data.incidence.Atom) :
    ∀ parent : M.data.incidence.Atom, ¬ M.data.incidence.Parent parent (lastAtom M hasAtom) := by
  intro parent relation
  have earlier := M.wellFormed.parentAcyclic.definition73AtomLinearization.indexOf_lt_of_parent relation
  unfold lastAtom at earlier
  rw [RawIncidence.Definition73AtomLinearization.indexOf_atomAt] at earlier
  have bound := (M.wellFormed.parentAcyclic.definition73AtomLinearization.indexOf parent).isLt
  change M.data.incidence.atomCount - 1 < _ at earlier
  omega

private theorem regularValue_iso {source target : LabeledMolecule}
    (iso : LabeledMoleculeIso source target)
    (rootLine : source.data.incidence.Line) (isRoot : source.data.layers.IsRootLine rootLine)
    (connected : ∀ line : source.data.incidence.Line,
      definition57ExactComponentOfLine source rootLine = definition57ExactComponentOfLine source line)
    (hasAtom : Nonempty source.data.incidence.Atom) {d : ℕ}
    {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (g : PhasePoint d → ℝ) (root : PhasePoint d) :
    regularValue source epsilon tau g root = regularValue target epsilon tau g root := by
  let current := lastAtom source hasAtom
  have sourceNoParent := lastAtom_noParent source hasAtom
  have targetNoParent : ∀ parent : target.data.incidence.Atom,
      ¬ target.data.incidence.Parent parent (iso.dataIso.incidenceIso.atomEquiv current) := by
    intro parent relation
    obtain ⟨original, rfl⟩ := iso.dataIso.incidenceIso.atomEquiv.surjective parent
    exact sourceNoParent original ((iso.dataIso.incidenceIso.parent_iff original current).mp relation)
  have fixedMap : fixedPhaseEquiv iso.dataIso.incidenceIso d
      (fun _ : FixedTopEdge source.data.incidence => root) =
      (fun _ : FixedTopEdge target.data.incidence => root) := by
    funext edge
    obtain ⟨original, rfl⟩ := (fixedEdgeEquiv iso.dataIso.incidenceIso).surjective edge
    exact MeasurableEquiv.piCongrLeft_apply_apply
      (β := fun _ : FixedTopEdge target.data.incidence => PhasePoint d)
      (fixedEdgeEquiv iso.dataIso.incidenceIso) (fun _ => root) original
  have canonical := iso.section14Canonical_signed_normalized_input_map rootLine isRoot connected
    current sourceNoParent targetNoParent epsilon (fun _ => root) tau g
  rw [fixedMap] at canonical
  exact (signedTerm_choices source _ _ _ _ positive tau g root).trans
    (canonical.trans (signedTerm_choices target _ _ _ _ positive tau g root))

private theorem paperRow_eq_boundary {parameters : Definition57Parameters} {ell d : ℕ}
    (M : Definition57ExactF parameters ell 1)
    (supported : M.1.data.IsFull ∧ M.1.data.incidence.linkCount = 0)
    (hasAtom : Nonempty M.1.data.incidence.Atom) {epsilon : ℝ} (positive : 0 < epsilon)
    (tau : PositiveLayerWidth) (g : PhasePoint d → ℝ) (phase : PhasePoint d) :
    actualFNativePaperRow (actualFNativePaperGeometry parameters ell) M epsilon tau g phase =
      regularValue (actualLeadingFullSourceBoundary M supported hasAtom) epsilon tau g
        (Kinetic.freeTransport (-((ell : ℝ) * (tau.val : ℝ))) phase) := by
  unfold actualFNativePaperRow
  rw [dite_eq_left supported, dite_eq_left hasAtom]
  dsimp only
  exact signedTerm_choices (actualLeadingFullSourceBoundary M supported hasAtom)
    _ _ _ _ positive tau g _

private theorem paperRow_iso {parameters : Definition57Parameters} {ell d : ℕ}
    (source target : Definition57ExactF parameters ell 1)
    (iso : LabeledMoleculeIso source.1 target.1)
    (sourceSupport : source.1.data.IsFull ∧ source.1.data.incidence.linkCount = 0)
    (targetSupport : target.1.data.IsFull ∧ target.1.data.incidence.linkCount = 0)
    (sourceHasAtom : Nonempty source.1.data.incidence.Atom)
    (targetHasAtom : Nonempty target.1.data.incidence.Atom)
    {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (g : PhasePoint d → ℝ) (phase : PhasePoint d) :
    actualFNativePaperRow (actualFNativePaperGeometry parameters ell) source epsilon tau g phase =
      actualFNativePaperRow (actualFNativePaperGeometry parameters ell) target epsilon tau g phase := by
  let first := (actualFNativePaperGeometry parameters ell).rooted source sourceSupport sourceHasAtom
  let second := (actualFNativePaperGeometry parameters ell).rooted target targetSupport targetHasAtom
  let lifted := iso.section14RootBoundary sourceSupport.2 first.uniqueRoot second.uniqueRoot
    first.connected second.connected sourceHasAtom targetHasAtom
  rw [paperRow_eq_boundary source sourceSupport sourceHasAtom positive,
    paperRow_eq_boundary target targetSupport targetHasAtom positive]
  exact regularValue_iso lifted (source.1.section14RootLine first.uniqueRoot)
    (source.1.section14RootLine_isRoot first.uniqueRoot)
    (source.1.section14RootBoundary_connected first.uniqueRoot first.connected sourceHasAtom)
    sourceHasAtom positive tau g _

private theorem paperRow_iso_from_source {parameters : Definition57Parameters} {ell d : ℕ}
    (source target : Definition57ExactF parameters ell 1)
    (iso : LabeledMoleculeIso source.1 target.1)
    (supported : source.1.data.IsFull ∧ source.1.data.incidence.linkCount = 0)
    (hasAtom : Nonempty source.1.data.incidence.Atom)
    {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (g : PhasePoint d → ℝ) (phase : PhasePoint d) :
    actualFNativePaperRow (actualFNativePaperGeometry parameters ell) source epsilon tau g phase =
      actualFNativePaperRow (actualFNativePaperGeometry parameters ell) target epsilon tau g phase := by
  have links : target.1.data.incidence.linkCount = source.1.data.incidence.linkCount := by
    simpa only [Identity.card] using (Fintype.card_congr iso.dataIso.incidenceIso.linkEquiv).symm
  have targetSupport : target.1.data.IsFull ∧ target.1.data.incidence.linkCount = 0 :=
    ⟨iso.dataIso.isFull_iff.mpr supported.1, links.trans supported.2⟩
  have targetHasAtom : Nonempty target.1.data.incidence.Atom :=
    Nonempty.map iso.dataIso.incidenceIso.atomEquiv hasAtom
  exact paperRow_iso source target iso supported targetSupport hasAtom targetHasAtom positive tau g phase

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

private def qualifiedEvent {d : ℕ} (M : LabeledMolecule)
    (edges : Fin 2 → M.data.incidence.Edge) (epsilon : ℝ) (tau : PositiveLayerWidth) :
    Set (Definition73AllEdgeRealAssociatedVariables d M.data.incidence) :=
  {state | state.2 ∈ definition73RealAssociatedTimeDomain M.data.layers tau ∧
    ∃ query, ActualContactORegularExtensionMajorant.qualifiedContactAt M.data edges epsilon tau state query}

private theorem qualifiedEvent_measurable {d : ℕ} (M : LabeledMolecule)
    (edges : Fin 2 → M.data.incidence.Edge) (hd : 2 ≤ d) {epsilon : ℝ}
    (positive : 0 < epsilon) (tau : PositiveLayerWidth) :
    MeasurableSet (qualifiedEvent M edges (d := d) epsilon tau) := by
  obtain ⟨reader, readerMeasurable, readerRead⟩ := exists_measurable_affinePrecollision_time hd positive
  let query := fun state : Definition73AllEdgeRealAssociatedVariables d M.data.incidence =>
    reader (state.1 (edges 0), state.1 (edges 1))
  have queryMeasurable : Measurable query := readerMeasurable.comp
    (((measurable_pi_apply (edges 0)).comp measurable_fst).prodMk
      ((measurable_pi_apply (edges 1)).comp measurable_fst))
  have contact : {state : Definition73AllEdgeRealAssociatedVariables d M.data.incidence |
      ∃ time, ActualContactORegularExtensionMajorant.qualifiedContactAt M.data edges epsilon tau state time} =
      {state | ActualContactORegularExtensionMajorant.qualifiedContactAt M.data edges epsilon tau state (query state)} := by
    ext state
    constructor
    · rintro ⟨time, qualified⟩
      have same : query state = time := readerRead _ _ time
        (velocity_ne_of_strict _ _ _ qualified.2.2.2.1)
        (freePrecollisional_of_strict epsilon positive _ _ _ qualified.2.2.2.1 qualified.2.2.2.2)
      change ActualContactORegularExtensionMajorant.qualifiedContactAt M.data edges epsilon tau state (query state)
      rw [same]
      exact qualified
    · exact fun qualified => ⟨query state, qualified⟩
  change MeasurableSet
    ({state : Definition73AllEdgeRealAssociatedVariables d M.data.incidence |
      state.2 ∈ definition73RealAssociatedTimeDomain M.data.layers tau} ∩
      {state | ∃ time, ActualContactORegularExtensionMajorant.qualifiedContactAt M.data edges epsilon tau state time})
  rw [contact]
  exact ((measurableSet_definition73RealAssociatedTimeDomain M.data.layers tau).preimage measurable_snd).inter
    (qualified_at_measurable M.data edges epsilon tau query queryMeasurable)

private abbrev rootData {parameters : Definition57Parameters} {ell : ℕ}
    (M : Definition57ExactF parameters ell 1)
    (supported : M.1.data.IsFull ∧ M.1.data.incidence.linkCount = 0)
    (hasAtom : Nonempty M.1.data.incidence.Atom) :=
  (actualFNativePaperGeometry parameters ell).rooted M supported hasAtom

private def ownKernel {parameters : Definition57Parameters} {ell d : ℕ}
    (M : Definition57ExactF parameters ell 1)
    (supported : M.1.data.IsFull ∧ M.1.data.incidence.linkCount = 0)
    (hasAtom : Nonempty M.1.data.incidence.Atom) (epsilon : ℝ) :
    Kernel (FixedTopPhase d (actualLeadingFullSourceBoundary M supported hasAtom).data.incidence)
      (Definition73AllEdgeRealAssociatedVariables d M.1.data.incidence) :=
  section14TopFixedKernel M.1 (rootData M supported hasAtom).uniqueRoot
    (rootData M supported hasAtom).connected hasAtom d epsilon

private def ownChart {parameters : Definition57Parameters} {ell d : ℕ}
    (M : Definition57ExactF parameters ell 1)
    (supported : M.1.data.IsFull ∧ M.1.data.incidence.linkCount = 0)
    (hasAtom : Nonempty M.1.data.incidence.Atom) (tau : PositiveLayerWidth) (phase : PhasePoint d) :
    FixedTopPhase d (actualLeadingFullSourceBoundary M supported hasAtom).data.incidence :=
  fun _ => Kinetic.freeTransport (-((M.1.data.layers.bounds.ellHi : ℝ) * (tau.1 : ℝ))) phase

private def pairEvent {parameters : Definition57Parameters} {ell d : ℕ}
    (M : Definition57ExactF parameters ell 1)
    (pair : M.1.data.incidence.Edge × M.1.data.incidence.Edge) (epsilon : ℝ) (tau : PositiveLayerWidth) :
    Set (Definition73AllEdgeRealAssociatedVariables d M.1.data.incidence) :=
  if pair.1 ≠ pair.2 then qualifiedEvent M.1 ![pair.1, pair.2] epsilon tau else ∅

private theorem pairEvent_measurable {parameters : Definition57Parameters} {ell d : ℕ}
    (M : Definition57ExactF parameters ell 1)
    (pair : M.1.data.incidence.Edge × M.1.data.incidence.Edge) (hd : 2 ≤ d) {epsilon : ℝ}
    (positive : 0 < epsilon) (tau : PositiveLayerWidth) :
    MeasurableSet (pairEvent M pair (d := d) epsilon tau) := by
  unfold pairEvent
  split_ifs
  · exact qualifiedEvent_measurable M.1 _ hd positive tau
  · exact MeasurableSet.empty

private def pairMass {parameters : Definition57Parameters} {ell d : ℕ}
    (M : Definition57ExactF parameters ell 1)
    (supported : M.1.data.IsFull ∧ M.1.data.incidence.linkCount = 0)
    (hasAtom : Nonempty M.1.data.incidence.Atom)
    (pair : M.1.data.incidence.Edge × M.1.data.incidence.Edge)
    (epsilon : ℝ) (tau : PositiveLayerWidth) (g : PhasePoint d → ℝ) (phase : PhasePoint d) : ℝ≥0∞ :=
  ENNReal.ofReal (associatedIntegralEpsilonFactor d M.1.data epsilon) *
    ∫⁻ state, (pairEvent M pair epsilon tau).indicator
      (fun state => ENNReal.ofReal |M.1.data.section14InputQ tau g state|) state
      ∂ownKernel M supported hasAtom epsilon (ownChart M supported hasAtom tau phase)

private def classContacts {parameters : Definition57Parameters} {ell d : ℕ}
    (cls : Definition511T parameters ell) (epsilon : ℝ) (tau : PositiveLayerWidth)
    (g : PhasePoint d → ℝ) (phase : PhasePoint d) : ℝ≥0∞ :=
  if supported : (Quotient.out cls).1.data.IsFull ∧ (Quotient.out cls).1.data.incidence.linkCount = 0 then
    if hasAtom : Nonempty (Quotient.out cls).1.data.incidence.Atom then
      ∑' pair, pairMass (Quotient.out cls) supported hasAtom pair epsilon tau g phase
    else 0
  else 0

private theorem paperRow_regularInput {parameters : Definition57Parameters} {ell d : ℕ}
    (M : Definition57ExactF parameters ell 1)
    (supported : M.1.data.IsFull ∧ M.1.data.incidence.linkCount = 0)
    (hasAtom : Nonempty M.1.data.incidence.Atom) {epsilon : ℝ} (positive : 0 < epsilon)
    (tau : PositiveLayerWidth) (g : PhasePoint d → ℝ) (phase : PhasePoint d) :
    actualFNativePaperRow (actualFNativePaperGeometry parameters ell) M epsilon tau g phase =
      associatedIntegralEpsilonFactor d M.1.data epsilon *
        ∫ state, overlapAtomSign M.1.data * M.1.data.section14InputQ tau g state
          ∂ownKernel M supported hasAtom epsilon (ownChart M supported hasAtom tau phase) := by
  let r := rootData M supported hasAtom
  let B := actualLeadingFullSourceBoundary M supported hasAtom
  have sameClock : M.1.data.layers.bounds.ellHi = ell := M.2.1.2.1.2
  have epsilonRead := M.1.section14RootBoundary_epsilonFactor r.uniqueRoot r.connected hasAtom d epsilon
  have kernelRead := section14TopFixedKernel_eq M.1 r.uniqueRoot r.connected hasAtom d positive
    (B.section14CanonicalLastSchedule r.current
      (fun parent relation => r.noParent parent
        ((M.1.section14RootBoundary_parent_iff r.uniqueRoot r.connected hasAtom parent r.current).mp relation)))
    B.section14CanonicalPresentations
  unfold actualFNativePaperRow
  rw [dite_eq_left supported, dite_eq_left hasAtom]
  dsimp only
  erw [← kernelRead, epsilonRead]
  unfold ownKernel ownChart
  rw [sameClock, integral_const_mul]
  have inputRead : (∫ state, B.data.section14InputQ tau g state
      ∂section14TopFixedKernel M.1 r.uniqueRoot r.connected hasAtom d epsilon
        (fun _ => Kinetic.freeTransport (-((ell : ℝ) * (tau.1 : ℝ))) phase)) =
      ∫ state, M.1.data.section14InputQ tau g state
        ∂section14TopFixedKernel M.1 r.uniqueRoot r.connected hasAtom d epsilon
          (fun _ => Kinetic.freeTransport (-((ell : ℝ) * (tau.1 : ℝ))) phase) := by
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (M.1.section14RootBoundary_inputQ r.uniqueRoot r.connected hasAtom tau g)
  erw [inputRead]
  dsimp only [overlapAtomSign, RawIncidence.overlapAtomNumber]
  let integralValue : ℝ := ∫ state, M.1.data.section14InputQ tau g state
    ∂section14TopFixedKernel M.1 r.uniqueRoot r.connected hasAtom d epsilon
      (fun _ => Kinetic.freeTransport (-((ell : ℝ) * (tau.1 : ℝ))) phase)
  change ((-1 : ℝ) ^ M.1.data.incidence.overlapAtoms.card) *
      associatedIntegralEpsilonFactor d M.1.data epsilon * integralValue =
    associatedIntegralEpsilonFactor d M.1.data epsilon *
      (((-1 : ℝ) ^ M.1.data.incidence.overlapAtoms.card) * integralValue)
  ring

private theorem paperSlot_eq_original {parameters : Definition57Parameters} {ell d : ℕ}
    (M : Definition57ExactF parameters ell 1)
    (supported : M.1.data.IsFull ∧ M.1.data.incidence.linkCount = 0)
    (hasAtom : Nonempty M.1.data.incidence.Atom)
    (permutation : NonrootLinePermutation
      (definition57ExactFRemark513NormalizedRepresentative parameters ell 1 M).1)
    {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (g : PhasePoint d → ℝ) (phase : PhasePoint d) :
    actualFNativePaperRow (actualFNativePaperGeometry parameters ell)
      (definition57ExactFRelabelByNonrootPermutation parameters ell 1
        (definition57ExactFRemark513NormalizedRepresentative parameters ell 1 M) permutation)
      epsilon tau g phase =
      actualFNativePaperRow (actualFNativePaperGeometry parameters ell) M epsilon tau g phase := by
  let P := definition57ExactFRemark513NormalizedRepresentative parameters ell 1 M
  let slot : Definition57ExactF parameters ell 1 :=
    definition57ExactFRelabelByNonrootPermutation parameters ell 1 P permutation
  let normalization : LabeledMoleculeIso M.1 P.1 := definition57ExactFRemark513NormalizationIso parameters ell 1 M
  let relabeling : LabeledMoleculeIso P.1 slot.1 := P.1.relabelByNonrootPermutationIso permutation
  let iso : LabeledMoleculeIso M.1 slot.1 := normalization.trans relabeling
  exact (paperRow_iso_from_source M slot iso supported hasAtom positive tau g phase).symm

private theorem residual_lintegral_le_pairs {d : ℕ} (p : Proposition325Parameters)
    (current : PositiveCumulantLayerIndex p.L)
    (M : Definition57ExactF ⟨p.Lambda current.1, p.Gamma⟩ current.1 1)
    (two : 2 ≤ p.Lambda current.1)
    (supported : M.1.data.IsFull ∧ M.1.data.incidence.linkCount = 0)
    (hasAtom : Nonempty M.1.data.incidence.Atom)
    (permutation : NonrootLinePermutation
      (definition57ExactFRemark513NormalizedRepresentative ⟨p.Lambda current.1, p.Gamma⟩ current.1 1 M).1)
    (hd : 2 ≤ d)
    (rhoZero : M.1.data.incidence.recollisionNumber M.1.wellFormed.bondOrientation Finset.univ = 0)
    (particleCap : M.1.data.incidence.lineCount < p.Lambda current.1)
    (g : PhasePoint d → ℝ) (gMeasurable : Measurable g) (gIntegrable : Integrable g volume)
    (phase : PhasePoint d) :
    ENNReal.ofReal (associatedIntegralEpsilonFactor d M.1.data p.epsilon) *
      (∫⁻ state, ENNReal.ofReal
        |actualCompletePointwiseCoveredNativeDensity p current M two supported permutation hd
          M.1.wellFormed.parentAcyclic.definition73AtomLinearization
          M.1.wellFormed.definition73AtomBranchPresentationFamily g state -
            overlapAtomSign M.1.data * M.1.data.section14InputQ p.tau g state|
        ∂ownKernel M supported hasAtom p.epsilon (ownChart M supported hasAtom p.tau phase)) ≤
      2 * ∑' pair, pairMass M supported hasAtom pair p.epsilon p.tau g phase := by
  let mu := ownKernel M supported hasAtom p.epsilon (ownChart M supported hasAtom p.tau phase)
  let Q := M.1.data.section14InputQ p.tau g
  let F := actualCompletePointwiseCoveredNativeDensity p current M two supported permutation hd
    M.1.wellFormed.parentAcyclic.definition73AtomLinearization
    M.1.wellFormed.definition73AtomBranchPresentationFamily g
  let weight := fun state => ENNReal.ofReal |Q state|
  let events := fun pair : M.1.data.incidence.Edge × M.1.data.incidence.Edge =>
    pairEvent M pair (d := d) p.epsilon p.tau
  obtain ⟨_, _, _, _, zero, bound, _, cover⟩ :=
    actualCompletePointwiseCoveredNativeDensity_spec p current M two supported permutation hd hasAtom
      M.1.wellFormed.parentAcyclic.definition73AtomLinearization
      M.1.wellFormed.definition73AtomBranchPresentationFamily g gMeasurable gIntegrable
  have signAbs : |overlapAtomSign M.1.data| = 1 := by
    simp only [overlapAtomSign, abs_pow, abs_neg, abs_one, one_pow]
  have pointwise : ∀ state, ENNReal.ofReal |F state - overlapAtomSign M.1.data * Q state| ≤
      2 * ∑ pair : M.1.data.incidence.Edge × M.1.data.incidence.Edge, (events pair).indicator weight state := by
    intro state
    by_cases residual : F state - overlapAtomSign M.1.data * Q state = 0
    · rw [residual, abs_zero, ENNReal.ofReal_zero]
      exact bot_le
    · have nonzeroQ : Q state ≠ 0 := by
        intro vanished
        apply residual
        have vanishedF : F state = 0 := zero state vanished
        rw [vanishedF, vanished, mul_zero, sub_self]
      have domain : state.2 ∈ definition73RealAssociatedTimeDomain M.1.data.layers p.tau := by
        by_contra outside
        apply nonzeroQ
        unfold Q MoleculeData.section14InputQ
        rw [ite_eq_right outside]
      obtain ⟨edges, owners, query, _, qualified⟩ := (cover state rhoZero particleCap residual).1
      have different : edges 0 ≠ edges 1 := fun equal => owners (congrArg _ equal)
      have inEvent : state ∈ events (edges 0, edges 1) := by
        change state ∈ pairEvent M (edges 0, edges 1) p.epsilon p.tau
        rw [pairEvent, ite_eq_left different]
        refine ⟨domain, query, ?_⟩
        have read : ![edges 0, edges 1] = edges := by funext i; fin_cases i <;> rfl
        rw [read]
        exact qualified
      have realBound : |F state - overlapAtomSign M.1.data * Q state| ≤ 2 * |Q state| := by
        calc
          _ ≤ |F state| + |overlapAtomSign M.1.data * Q state| := abs_sub _ _
          _ ≤ |Q state| + |overlapAtomSign M.1.data * Q state| := by
            have pointBound : |F state| ≤ |Q state| := bound state
            exact add_le_add pointBound le_rfl
          _ = _ := by rw [abs_mul, signAbs, one_mul]; ring
      calc
        _ ≤ ENNReal.ofReal ((2 : ℝ) * |Q state|) := ENNReal.ofReal_le_ofReal realBound
        _ = 2 * weight state := by
          dsimp only [weight]
          rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
          norm_num
        _ = 2 * (events (edges 0, edges 1)).indicator weight state := by rw [Set.indicator_of_mem inEvent]
        _ ≤ _ := by
          have single : (events (edges 0, edges 1)).indicator weight state ≤
              ∑ pair : M.1.data.incidence.Edge × M.1.data.incidence.Edge,
                (events pair).indicator weight state :=
            Finset.single_le_sum
              (f := fun pair : M.1.data.incidence.Edge × M.1.data.incidence.Edge =>
                (events pair).indicator weight state)
              (fun _ _ => bot_le) (Finset.mem_univ (edges 0, edges 1))
          exact mul_le_mul_right single (2 : ℝ≥0∞)
  have integralBound : (∫⁻ state, ENNReal.ofReal |F state - overlapAtomSign M.1.data * Q state| ∂mu) ≤
      2 * ∑' pair, ∫⁻ state, (events pair).indicator weight state ∂mu := by
    calc
      _ ≤ ∫⁻ state, 2 * ∑ pair, (events pair).indicator weight state ∂mu := lintegral_mono pointwise
      _ = 2 * ∑ pair, ∫⁻ state, (events pair).indicator weight state ∂mu := by
        rw [lintegral_const_mul' _ _ (by norm_num), lintegral_finsetSum Finset.univ]
        intro pair _
        exact (M.1.data.section14InputQ_measurable p.tau g gMeasurable).abs.ennreal_ofReal.indicator
          (pairEvent_measurable M pair hd p.epsilon_positive p.tau)
      _ = _ := by rw [tsum_fintype]
  calc
    _ ≤ ENNReal.ofReal (associatedIntegralEpsilonFactor d M.1.data p.epsilon) *
        (2 * ∑' pair, ∫⁻ state, (events pair).indicator weight state ∂mu) := mul_le_mul_right integralBound _
    _ = _ := by
      rw [← mul_assoc, mul_comm _ (2 : ℝ≥0∞), mul_assoc, ← ENNReal.tsum_mul_left]
      rfl

private theorem coveredRow_input {d : ℕ} (p : Proposition325Parameters)
    (current : PositiveCumulantLayerIndex p.L)
    (M : Definition57ExactF ⟨p.Lambda current.1, p.Gamma⟩ current.1 1)
    (two : 2 ≤ p.Lambda current.1)
    (supported : M.1.data.IsFull ∧ M.1.data.incidence.linkCount = 0)
    (hasAtom : Nonempty M.1.data.incidence.Atom)
    (permutation : NonrootLinePermutation
      (definition57ExactFRemark513NormalizedRepresentative ⟨p.Lambda current.1, p.Gamma⟩ current.1 1 M).1)
    (hd : 2 ≤ d) (g : PhasePoint d → ℝ) (phase : PhasePoint d) :
    actualCompletePointwiseCoveredNativeRow p current M two supported permutation hasAtom hd
      M.1.wellFormed.parentAcyclic.definition73AtomLinearization
      M.1.wellFormed.definition73AtomBranchPresentationFamily g phase =
      associatedIntegralEpsilonFactor d M.1.data p.epsilon *
        ∫ state, actualCompletePointwiseCoveredNativeDensity p current M two supported permutation hd
          M.1.wellFormed.parentAcyclic.definition73AtomLinearization
          M.1.wellFormed.definition73AtomBranchPresentationFamily g state
          ∂ownKernel M supported hasAtom p.epsilon (ownChart M supported hasAtom p.tau phase) := by
  unfold actualCompletePointwiseCoveredNativeRow
  unfold ownKernel ownChart
  rw [M.2.1.2.1.2]
  rfl

private theorem slot_bound {d : ℕ} (p : Proposition325Parameters)
    (current : PositiveCumulantLayerIndex p.L)
    (M : Definition57ExactF ⟨p.Lambda current.1, p.Gamma⟩ current.1 1)
    (two : 2 ≤ p.Lambda current.1)
    (supported : M.1.data.IsFull ∧ M.1.data.incidence.linkCount = 0)
    (hasAtom : Nonempty M.1.data.incidence.Atom)
    (permutation : NonrootLinePermutation
      (definition57ExactFRemark513NormalizedRepresentative ⟨p.Lambda current.1, p.Gamma⟩ current.1 1 M).1)
    (hd : 2 ≤ d)
    (rhoZero : M.1.data.incidence.recollisionNumber M.1.wellFormed.bondOrientation Finset.univ = 0)
    (particleCap : M.1.data.incidence.lineCount < p.Lambda current.1)
    (g : PhasePoint d → ℝ) (gMeasurable : Measurable g) (gIntegrable : Integrable g volume)
    (phase : PhasePoint d) :
    ENNReal.ofReal |actualCompletePointwiseCoveredNativeRow p current M two supported permutation hasAtom hd
      M.1.wellFormed.parentAcyclic.definition73AtomLinearization
      M.1.wellFormed.definition73AtomBranchPresentationFamily g phase -
      actualFNativePaperRow (actualFNativePaperGeometry ⟨p.Lambda current.1, p.Gamma⟩ current.1)
        (definition57ExactFRelabelByNonrootPermutation ⟨p.Lambda current.1, p.Gamma⟩ current.1 1
          (definition57ExactFRemark513NormalizedRepresentative ⟨p.Lambda current.1, p.Gamma⟩ current.1 1 M)
          permutation) p.epsilon p.tau g phase| ≤
      2 * ∑' pair, pairMass M supported hasAtom pair p.epsilon p.tau g phase := by
  let F := actualCompletePointwiseCoveredNativeDensity p current M two supported permutation hd
    M.1.wellFormed.parentAcyclic.definition73AtomLinearization
    M.1.wellFormed.definition73AtomBranchPresentationFamily g
  let S := fun state : Definition73AllEdgeRealAssociatedVariables d M.1.data.incidence =>
    overlapAtomSign M.1.data * M.1.data.section14InputQ p.tau g state
  let mu := ownKernel M supported hasAtom p.epsilon (ownChart M supported hasAtom p.tau phase)
  have measurableF : Measurable F :=
    (actualCompletePointwiseCoveredNativeDensity_spec p current M two supported permutation hd hasAtom
      M.1.wellFormed.parentAcyclic.definition73AtomLinearization
      M.1.wellFormed.definition73AtomBranchPresentationFamily g gMeasurable gIntegrable).1
  have measurableS : Measurable S :=
    (M.1.data.section14InputQ_measurable p.tau g gMeasurable).const_mul _
  have positiveE := associatedIntegralEpsilonFactor_pos (data := M.1.data) (d := d) p.epsilon_positive
  rw [paperSlot_eq_original M supported hasAtom permutation p.epsilon_positive p.tau g phase,
    paperRow_regularInput M supported hasAtom p.epsilon_positive p.tau g phase,
    coveredRow_input p current M two supported hasAtom permutation hd g phase,
    ← mul_sub, abs_mul, abs_of_pos positiveE, ENNReal.ofReal_mul positiveE.le]
  calc
    _ ≤ ENNReal.ofReal (associatedIntegralEpsilonFactor d M.1.data p.epsilon) *
        ∫⁻ state, ENNReal.ofReal |F state - S state| ∂mu :=
      mul_le_mul_right (integral_diff_abs_le mu F S measurableF measurableS) _
    _ ≤ _ := residual_lintegral_le_pairs p current M two supported hasAtom permutation hd
      rhoZero particleCap g gMeasurable gIntegrable phase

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

private theorem contacts_read {parameters : Definition57Parameters} {ell d : ℕ}
    (epsilon : ℝ) (tau : PositiveLayerWidth) (g : PhasePoint d → ℝ) (phase : PhasePoint d) :
    Section14ActualContactOOwnRootMajorant.contactOwnRootOrbitPairSum parameters ell epsilon tau g phase =
      ∑' cls : Definition511T parameters ell, classContacts cls epsilon tau g phase := by
  unfold Section14ActualContactOOwnRootMajorant.contactOwnRootOrbitPairSum
  apply tsum_congr
  intro cls
  change (∑ _ : NonrootLinePermutation (Quotient.out cls).1,
    ∑' pair : (Quotient.out cls).1.data.incidence.Edge × (Quotient.out cls).1.data.incidence.Edge,
      (if supported : (Quotient.out cls).1.data.IsFull ∧ (Quotient.out cls).1.data.incidence.linkCount = 0 then
        if hasAtom : Nonempty (Quotient.out cls).1.data.incidence.Atom then
          if pair.1 ≠ pair.2 then
            ENNReal.ofReal (associatedIntegralEpsilonFactor d (Quotient.out cls).1.data epsilon) *
              ∫⁻ state, (qualifiedEvent (Quotient.out cls).1 ![pair.1, pair.2] epsilon tau).indicator
                (fun state => ENNReal.ofReal |(Quotient.out cls).1.data.section14InputQ tau g state|) state
                ∂ownKernel (Quotient.out cls) supported hasAtom epsilon
                  (ownChart (Quotient.out cls) supported hasAtom tau phase)
          else 0
        else 0
      else 0)) / ((definition537Definition511FParticleCount cls - 1).factorial : ℝ≥0∞) = _
  by_cases supported : (Quotient.out cls).1.data.IsFull ∧ (Quotient.out cls).1.data.incidence.linkCount = 0
  · by_cases hasAtom : Nonempty (Quotient.out cls).1.data.incidence.Atom
    · simp only [dite_eq_left supported, dite_eq_left hasAtom]
      have pairRead (pair : (Quotient.out cls).1.data.incidence.Edge ×
          (Quotient.out cls).1.data.incidence.Edge) :
        (if pair.1 ≠ pair.2 then
          ENNReal.ofReal (associatedIntegralEpsilonFactor d (Quotient.out cls).1.data epsilon) *
            ∫⁻ state, (qualifiedEvent (Quotient.out cls).1 ![pair.1, pair.2] epsilon tau).indicator
              (fun state => ENNReal.ofReal |(Quotient.out cls).1.data.section14InputQ tau g state|) state
              ∂ownKernel (Quotient.out cls) supported hasAtom epsilon
                (ownChart (Quotient.out cls) supported hasAtom tau phase)
          else 0) = pairMass (Quotient.out cls) supported hasAtom pair epsilon tau g phase := by
        by_cases different : pair.1 ≠ pair.2
        · simp only [pairMass, pairEvent, ite_eq_left different]
        · simp only [ite_eq_right different, pairMass, pairEvent, Set.indicator_empty,
            lintegral_zero, mul_zero]
      change (∑ _ : NonrootLinePermutation (Quotient.out cls).1,
        ∑' pair : (Quotient.out cls).1.data.incidence.Edge × (Quotient.out cls).1.data.incidence.Edge,
          (if pair.1 ≠ pair.2 then
            ENNReal.ofReal (associatedIntegralEpsilonFactor d (Quotient.out cls).1.data epsilon) *
              ∫⁻ state, (qualifiedEvent (Quotient.out cls).1 ![pair.1, pair.2] epsilon tau).indicator
                (fun state => ENNReal.ofReal |(Quotient.out cls).1.data.section14InputQ tau g state|) state
                ∂ownKernel (Quotient.out cls) supported hasAtom epsilon
                  (ownChart (Quotient.out cls) supported hasAtom tau phase)
            else 0)) / ((definition537Definition511FParticleCount cls - 1).factorial : ℝ≥0∞) = _
      have sumRead := tsum_congr
        (L := SummationFilter.unconditional
          ((Quotient.out cls).1.data.incidence.Edge × (Quotient.out cls).1.data.incidence.Edge)) pairRead
      rw [sumRead]
      simp only [classContacts, dite_eq_left supported, dite_eq_left hasAtom]
      rw [Finset.sum_const, Finset.card_univ, NonrootLinePermutation.card,
        original_nonroot_count, nsmul_eq_mul, mul_comm]
      exact ENNReal.mul_div_cancel_right
        (by exact_mod_cast Nat.factorial_ne_zero (definition537Definition511FParticleCount cls - 1))
        (ENNReal.natCast_ne_top _)
    · simp only [classContacts, dite_eq_left supported, dite_eq_right hasAtom, tsum_zero,
        Finset.sum_const_zero]
      exact ENNReal.zero_div
  · simp only [classContacts, dite_eq_right supported, tsum_zero, Finset.sum_const_zero]
    exact ENNReal.zero_div

private def paperClass {parameters : Definition57Parameters} {ell d : ℕ}
    (cls : Definition511T parameters ell) (epsilon : ℝ) (tau : PositiveLayerWidth)
    (g : PhasePoint d → ℝ) (phase : PhasePoint d) : ℝ :=
  let P := definition57ExactFRemark513NormalizedRepresentative parameters ell 1 (Quotient.out cls)
  (∑ permutation : NonrootLinePermutation P.1,
    actualFNativePaperRow (actualFNativePaperGeometry parameters ell)
      (definition57ExactFRelabelByNonrootPermutation parameters ell 1 P permutation) epsilon tau g phase) /
    ((definition537Definition511FParticleCount cls - 1).factorial : ℝ)

private theorem average_abs_le {I : Type*} [Fintype I]
    (value : I → ℝ) (mass : ℝ≥0∞) (denominator : ℝ) (positive : 0 < denominator)
    (slotBound : ∀ index, ENNReal.ofReal |value index| ≤ mass) :
    ENNReal.ofReal |(∑ index, value index) / denominator| ≤
      (∑ _ : I, mass) / ENNReal.ofReal denominator := by
  rw [abs_div, abs_of_pos positive, ENNReal.ofReal_div_of_pos positive]
  apply ENNReal.div_le_div_right
  exact (show ENNReal.ofReal |∑ index, value index| ≤ ∑ index, ENNReal.ofReal |value index| from by
    simpa only [Real.enorm_eq_ofReal_abs] using enorm_sum_le Finset.univ value).trans
    (Finset.sum_le_sum (fun index _ => slotBound index))

private theorem class_bound {d : ℕ} (p : Proposition325Parameters)
    (current : PositiveCumulantLayerIndex p.L)
    (cls : Definition511T ⟨p.Lambda current.1, p.Gamma⟩ current.1)
    (two : 2 ≤ p.Lambda current.1) (hd : 2 ≤ d)
    (supported : (Quotient.out cls).1.data.IsFull ∧ (Quotient.out cls).1.data.incidence.linkCount = 0)
    (hasAtom : Nonempty (Quotient.out cls).1.data.incidence.Atom)
    (rhoZero : (Quotient.out cls).1.data.incidence.recollisionNumber
      (Quotient.out cls).1.wellFormed.bondOrientation Finset.univ = 0)
    (particleCap : (Quotient.out cls).1.data.incidence.lineCount < p.Lambda current.1)
    (g : PhasePoint d → ℝ) (gMeasurable : Measurable g) (gIntegrable : Integrable g volume)
    (phase : PhasePoint d) :
    ENNReal.ofReal |actualCompletePointwiseCoveredNativeClass p current cls two hd g phase -
      paperClass cls p.epsilon p.tau g phase| ≤ 2 * classContacts cls p.epsilon p.tau g phase := by
  let M := Quotient.out cls
  let P := definition57ExactFRemark513NormalizedRepresentative ⟨p.Lambda current.1, p.Gamma⟩ current.1 1 M
  let native := fun permutation : NonrootLinePermutation P.1 =>
    actualCompletePointwiseCoveredNativeRow p current M two supported permutation hasAtom hd
      M.1.wellFormed.parentAcyclic.definition73AtomLinearization
      M.1.wellFormed.definition73AtomBranchPresentationFamily g phase
  let paper := fun permutation : NonrootLinePermutation P.1 =>
    actualFNativePaperRow (actualFNativePaperGeometry ⟨p.Lambda current.1, p.Gamma⟩ current.1)
      (definition57ExactFRelabelByNonrootPermutation ⟨p.Lambda current.1, p.Gamma⟩ current.1 1 P permutation)
      p.epsilon p.tau g phase
  let denominator : ℝ := ((definition537Definition511FParticleCount cls - 1).factorial : ℝ)
  let mass := 2 * ∑' pair, pairMass M supported hasAtom pair p.epsilon p.tau g phase
  have read : actualCompletePointwiseCoveredNativeClass p current cls two hd g phase -
      paperClass cls p.epsilon p.tau g phase = (∑ permutation, (native permutation - paper permutation)) / denominator := by
    unfold actualCompletePointwiseCoveredNativeClass
    rw [dite_eq_left supported, dite_eq_left hasAtom]
    erw [ite_eq_left (show M.1.data.incidence.recollisionNumber M.1.wellFormed.bondOrientation Finset.univ = 0 ∧
      M.1.data.incidence.lineCount < p.Lambda current.1 from ⟨rhoZero, particleCap⟩)]
    change (∑ permutation, native permutation) / denominator -
      (∑ permutation, paper permutation) / denominator = _
    rw [Finset.sum_sub_distrib]
    ring
  have denominatorPositive : 0 < denominator := by
    change 0 < ((definition537Definition511FParticleCount cls - 1).factorial : ℝ)
    exact_mod_cast Nat.factorial_pos _
  have bounded := average_abs_le (fun permutation => native permutation - paper permutation)
    mass denominator denominatorPositive (fun permutation =>
      slot_bound p current M two supported hasAtom permutation hd rhoZero particleCap g gMeasurable gIntegrable phase)
  rw [read]
  apply bounded.trans_eq
  have nonroot : P.1.data.layers.nonrootLineNumber = definition537Definition511FParticleCount cls - 1 := by
    change M.1.data.layers.nonrootLineNumber = _
    exact original_nonroot_count cls
  simp only [classContacts, dite_eq_left supported, dite_eq_left hasAtom]
  rw [Finset.sum_const, Finset.card_univ, NonrootLinePermutation.card, nonroot, nsmul_eq_mul]
  have denominatorRead : ENNReal.ofReal denominator =
      ((definition537Definition511FParticleCount cls - 1).factorial : ℝ≥0∞) := by
    dsimp only [denominator]
    simp only [ENNReal.ofReal_natCast]
  rw [denominatorRead, mul_comm]
  exact ENNReal.mul_div_cancel_right
    (by exact_mod_cast Nat.factorial_ne_zero (definition537Definition511FParticleCount cls - 1))
    (ENNReal.natCast_ne_top _)

private def selected (p : Proposition325Parameters) (current : PositiveCumulantLayerIndex p.L)
    (cls : Definition511T ⟨p.Lambda current.1, p.Gamma⟩ current.1) : Prop :=
  (Quotient.out cls).1.data.IsFull ∧ (Quotient.out cls).1.data.incidence.linkCount = 0 ∧
    Nonempty (Quotient.out cls).1.data.incidence.Atom ∧
    (Quotient.out cls).1.data.incidence.recollisionNumber
      (Quotient.out cls).1.wellFormed.bondOrientation Finset.univ = 0 ∧
    (Quotient.out cls).1.data.incidence.lineCount < p.Lambda current.1

/-- The actual covered leading sum differs from the literal original paper
orbit sum by at most the same error-class whole-Q mass at EVERY physical
root. The residual two is paid once and the insertion count supplies the
other 2(B+1); no finite mass, numerical rate or fiber-L1 premise is added. -/
theorem actualCompletePointwiseCoveredNative_positiveLeadingResidual_le_errorOwnRoot
    {d : ℕ} (p : Proposition325Parameters) (current : PositiveCumulantLayerIndex p.L)
    (two : 2 ≤ p.Lambda current.1) (hd : 2 ≤ d)
    (g : PhasePoint d → ℝ) (gMeasurable : Measurable g) (gIntegrable : Integrable g volume) :
    let parameters : Definition57Parameters := ⟨p.Lambda current.1, p.Gamma⟩
    let earlier := p.tParameters current
    let selector := fun cls : Definition511T parameters current.1 =>
      (Quotient.out cls).1.data.IsFull ∧ (Quotient.out cls).1.data.incidence.linkCount = 0 ∧
      Nonempty (Quotient.out cls).1.data.incidence.Atom ∧
      (Quotient.out cls).1.data.incidence.recollisionNumber
        (Quotient.out cls).1.wellFormed.bondOrientation Finset.univ = 0 ∧
      (Quotient.out cls).1.data.incidence.lineCount < p.Lambda current.1
    let originalPaperClass := fun cls : Definition511T parameters current.1 =>
      let P := definition57ExactFRemark513NormalizedRepresentative parameters current.1 1 (Quotient.out cls)
      fun phase : PhasePoint d => (∑ permutation : NonrootLinePermutation P.1,
        actualFNativePaperRow (actualFNativePaperGeometry parameters current.1)
          (definition57ExactFRelabelByNonrootPermutation parameters current.1 1 P permutation)
          p.epsilon p.tau g phase) / ((definition537Definition511FParticleCount cls - 1).factorial : ℝ)
    ∀ phase : PhasePoint d,
      ENNReal.ofReal |(∑' cls : Definition511T parameters current.1,
        if selector cls then actualCompletePointwiseCoveredNativeClass p current cls two hd g phase else 0) -
        (∑' cls : Definition511T parameters current.1,
          if selector cls then originalPaperClass cls phase else 0)| ≤
        (4 * (earlier.exactTAtomBound + 1) : ℝ≥0∞) *
          Section14ActualContactOOwnRootMajorant.errorOwnRootWholeQClassSum earlier p.epsilon p.tau g phase := by
  dsimp only
  intro phase
  let parameters : Definition57Parameters := ⟨p.Lambda current.1, p.Gamma⟩
  letI : Finite (Definition511T parameters current.1) := definition511F_finite
  letI : Fintype (Definition511T parameters current.1) := Fintype.ofFinite _
  let native := fun cls : Definition511T parameters current.1 =>
    if (Quotient.out cls).1.data.IsFull ∧ (Quotient.out cls).1.data.incidence.linkCount = 0 ∧
        Nonempty (Quotient.out cls).1.data.incidence.Atom ∧
        (Quotient.out cls).1.data.incidence.recollisionNumber
          (Quotient.out cls).1.wellFormed.bondOrientation Finset.univ = 0 ∧
        (Quotient.out cls).1.data.incidence.lineCount < p.Lambda current.1 then
      actualCompletePointwiseCoveredNativeClass p current cls two hd g phase else 0
  let paper := fun cls : Definition511T parameters current.1 =>
    if (Quotient.out cls).1.data.IsFull ∧ (Quotient.out cls).1.data.incidence.linkCount = 0 ∧
        Nonempty (Quotient.out cls).1.data.incidence.Atom ∧
        (Quotient.out cls).1.data.incidence.recollisionNumber
          (Quotient.out cls).1.wellFormed.bondOrientation Finset.univ = 0 ∧
        (Quotient.out cls).1.data.incidence.lineCount < p.Lambda current.1 then
      paperClass cls p.epsilon p.tau g phase else 0
  have classBound (cls : Definition511T parameters current.1) :
      ENNReal.ofReal |native cls - paper cls| ≤ 2 * classContacts cls p.epsilon p.tau g phase := by
    by_cases active : selected p current cls
    · have literal : (Quotient.out cls).1.data.IsFull ∧ (Quotient.out cls).1.data.incidence.linkCount = 0 ∧
          Nonempty (Quotient.out cls).1.data.incidence.Atom ∧
          (Quotient.out cls).1.data.incidence.recollisionNumber
            (Quotient.out cls).1.wellFormed.bondOrientation Finset.univ = 0 ∧
          (Quotient.out cls).1.data.incidence.lineCount < p.Lambda current.1 := active
      have fields := active
      obtain ⟨full, links, hasAtom, rhoZero, particleCap⟩ := fields
      simp only [native, paper, ite_eq_left literal]
      exact class_bound p current cls two hd ⟨full, links⟩ hasAtom rhoZero particleCap
        g gMeasurable gIntegrable phase
    · have literal : ¬ ((Quotient.out cls).1.data.IsFull ∧ (Quotient.out cls).1.data.incidence.linkCount = 0 ∧
          Nonempty (Quotient.out cls).1.data.incidence.Atom ∧
          (Quotient.out cls).1.data.incidence.recollisionNumber
            (Quotient.out cls).1.wellFormed.bondOrientation Finset.univ = 0 ∧
          (Quotient.out cls).1.data.incidence.lineCount < p.Lambda current.1) := active
      simp only [native, paper, ite_eq_right literal, sub_self, abs_zero, ENNReal.ofReal_zero]
      exact bot_le
  have agreement : Definition57320ExactTParameterAgreement parameters current.1 (p.tParameters current) :=
    ⟨rfl, rfl, rfl⟩
  change ENNReal.ofReal |(∑' cls, native cls) - (∑' cls, paper cls)| ≤ _
  rw [tsum_fintype, tsum_fintype, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ cls, ENNReal.ofReal |native cls - paper cls| := by
      simpa only [Real.enorm_eq_ofReal_abs] using enorm_sum_le Finset.univ (fun cls => native cls - paper cls)
    _ ≤ ∑ cls, 2 * classContacts cls p.epsilon p.tau g phase :=
      Finset.sum_le_sum (fun cls _ => classBound cls)
    _ = 2 * Section14ActualContactOOwnRootMajorant.contactOwnRootOrbitPairSum
        parameters current.1 p.epsilon p.tau g phase := by
      rw [contacts_read, tsum_fintype, Finset.mul_sum]
    _ ≤ 2 * ((2 * ((p.tParameters current).exactTAtomBound + 1) : ℝ≥0∞) *
        Section14ActualContactOOwnRootMajorant.errorOwnRootWholeQClassSum
          (p.tParameters current) p.epsilon p.tau g phase) :=
      mul_le_mul_right (Section14ActualContactOOwnRootMajorant.contactOwnRootOrbitPairSum_le_errorOwnRootWholeQClassSum
        agreement hd p.epsilon p.epsilon_positive p.tau g gMeasurable phase) _
    _ = _ := by
      ring

end
end Boltzmann.Main.Section14ActualCompletePointwiseCoveredLeadingResidual
