module

public import Boltzmann.Molecule.ActualContactORegularState
public import Boltzmann.Molecule.Definition73RegularExtensionIntegral
public import Boltzmann.Molecule.Section14InputTwist
public import Boltzmann.Molecule.AssociatedIntegral
public import Boltzmann.HardSphere.Section5MeasurableIncomingContactTime

/-!
# The actual qualified-contact contribution is below its O extension

For two fixed original edges, the strict contact event retains the whole
associated time domain and the original physical root test. The genuine
forward O factory supplies a regular expanded state with every original
bottom and top phase. Its literal bottom bijection preserves ordinary
product volume. The scheduled regular-joint bottom law then gives the
nonnegative weighted comparison, including the entire original input Q
and exactly one epsilon prefactor.

An empty source event contributes zero. A nonempty event itself produces
the expanded well-formedness and schedule; no target regularity, source
coverage, physical BODY implication or residual estimate is assumed.
The BODY/ordered/AL-prime coverage and finite creation-preimage count needed
for (5.85) remain separate consumers.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualContactORegularExtensionMajorant

open Classical MeasureTheory Set
open scoped NNReal ENNReal InnerProductSpace BigOperators

noncomputable section

variable {d : ℕ} (source : MoleculeData)
  (edges : Fin 2 → source.incidence.Edge)

/-- The actual old-to-expanded bottom chart, retaining every bottom end. -/
def bottomPhaseEquiv (sourceWellFormed : source.WellFormed)
    (different : edges 0 ≠ edges 1) (d : ℕ) :
    Definition73BottomEndPhaseConfiguration d source.incidence ≃ᵐ
      Definition73BottomEndPhaseConfiguration d (ActualContactOInsertion.raw source edges) :=
  MeasurableEquiv.piCongrLeft (fun _ => PhasePoint d)
    (ActualContactOInsertion.bottomEndEquiv source edges
      sourceWellFormed.linePathWellFormed different)

/-- The original physical contact clock, cells and strict upper endpoints.
These are qualifications inside the event, not a target-support premise. -/
def qualifiedContactAt (epsilon : ℝ) (tau : PositiveLayerWidth)
    (state : Definition73AllEdgeRealAssociatedVariables d source.incidence)
    (query : ℝ≥0) : Prop :=
  ((((source.layers.bounds.top).1 : ℝ) - 1) * (tau.1 : ℝ) < (query : ℝ) ∧
    (query : ℝ) < ((source.layers.bounds.top).1 : ℝ) * (tau.1 : ℝ)) ∧
  (∀ i, query ∈ definition73EdgeTimeCell state.2 (edges i)) ∧
  (∀ i atom, source.incidence.EdgeAtAtomOnSide atom .bottom (edges i) →
    (query : ℝ) < state.2 atom) ∧
  (query : ℝ) ∈ definition73IncomingTimes
    ((state.1 (edges 0)).1 - (state.1 (edges 1)).1)
    ((state.1 (edges 0)).2 - (state.1 (edges 1)).2) ∧
  ‖(state.1 (edges 0)).1 - (state.1 (edges 1)).1 +
    (query : ℝ) • ((state.1 (edges 0)).2 - (state.1 (edges 1)).2)‖ = epsilon

/-- The qualified contact event at the same original physical root. -/
def qualifiedContactRootEvent (sourceWellFormed : source.WellFormed)
    (epsilon : ℝ) (tau : PositiveLayerWidth)
    (root : {line : source.incidence.Line // source.layers.IsRootLine line})
    (test : Set (PhasePoint d)) :
    Set (Definition73AllEdgeRealAssociatedVariables d source.incidence) :=
  {state | state.2 ∈ definition73RealAssociatedTimeDomain source.layers tau ∧
    Kinetic.freeTransport (((source.layers.bounds.top).1 : ℝ) * (tau.1 : ℝ))
      (state.1 (sourceWellFormed.lineEndWellFormed.topEndOf root.1).1) ∈ test ∧
    ∃ query, qualifiedContactAt source edges epsilon tau state query}

/-- The expanded whole-domain event reads the transported ORIGINAL root
top end, including when the chosen root edge was split by the insertion. -/
def expandedDomainRootEvent (sourceWellFormed : source.WellFormed)
    (linkFree : source.incidence.linkCount = 0) (different : edges 0 ≠ edges 1)
    (tau : PositiveLayerWidth)
    (root : {line : source.incidence.Line // source.layers.IsRootLine line})
    (test : Set (PhasePoint d)) :
    Set (Definition73AllEdgeRealAssociatedVariables d (ActualContactOInsertion.raw source edges)) :=
  {state | state.2 ∈ definition73RealAssociatedTimeDomain
      (ActualContactOInsertion.data source edges linkFree).layers tau ∧
    Kinetic.freeTransport (((source.layers.bounds.top).1 : ℝ) * (tau.1 : ℝ))
      (state.1 ((ActualContactOInsertion.topEndEquiv source edges
        sourceWellFormed.linePathWellFormed different)
          (sourceWellFormed.lineEndWellFormed.topEndOf root.1)).1) ∈ test}

private theorem bottomPhaseEquiv_apply (sourceWellFormed : source.WellFormed)
    (different : edges 0 ≠ edges 1)
    (bottom : Definition73BottomEndPhaseConfiguration d source.incidence)
    (edge : (ActualContactOInsertion.raw source edges).BottomEnd) :
    bottomPhaseEquiv source edges sourceWellFormed different d bottom edge =
      bottom ((ActualContactOInsertion.bottomEndEquiv source edges
        sourceWellFormed.linePathWellFormed different).symm edge) := by
  let ends := ActualContactOInsertion.bottomEndEquiv source edges
    sourceWellFormed.linePathWellFormed different
  change (MeasurableEquiv.piCongrLeft
    (fun _ : (ActualContactOInsertion.raw source edges).BottomEnd => PhasePoint d) ends)
      bottom edge = bottom (ends.symm edge)
  obtain ⟨original, rfl⟩ := ends.surjective edge
  rw [Equiv.symm_apply_apply]
  exact MeasurableEquiv.piCongrLeft_apply_apply
    (β := fun _ : (ActualContactOInsertion.raw source edges).BottomEnd => PhasePoint d)
    ends bottom original

private theorem bottomPhaseEquiv_preserving (sourceWellFormed : source.WellFormed)
    (different : edges 0 ≠ edges 1) :
    MeasurePreserving (bottomPhaseEquiv source edges sourceWellFormed different d)
      volume volume :=
  volume_measurePreserving_piCongrLeft (fun _ => PhasePoint d)
    (ActualContactOInsertion.bottomEndEquiv source edges
      sourceWellFormed.linePathWellFormed different)

private theorem free_relativePosition (first second : PhasePoint d) (query : ℝ) :
    (Kinetic.freeTransport query first).1 - (Kinetic.freeTransport query second).1 =
      first.1 - second.1 + query • (first.2 - second.2) := by
  unfold Kinetic.freeTransport
  module

private theorem freePrecollisional_of_strict (epsilon : ℝ) (positive : 0 < epsilon)
    (first second : PhasePoint d) (query : ℝ)
    (incoming : query ∈ definition73IncomingTimes
      (first.1 - second.1) (first.2 - second.2))
    (radius : ‖first.1 - second.1 + query • (first.2 - second.2)‖ = epsilon) :
    HardSphere.Precollisional epsilon (Kinetic.freeTransport query first)
      (Kinetic.freeTransport query second) := by
  let normal := epsilon⁻¹ • (first.1 - second.1 + query • (first.2 - second.2))
  refine ⟨normal, ⟨?_, ?_⟩, ?_⟩
  · change (Kinetic.freeTransport query first).1 - (Kinetic.freeTransport query second).1 =
      epsilon • normal
    rw [free_relativePosition]
    dsimp only [normal]
    rw [smul_smul, mul_inv_cancel₀ positive.ne', one_smul]
  · change ‖normal‖ = 1
    dsimp only [normal]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr positive),
      radius, inv_mul_cancel₀ positive.ne']
  · change ⟪first.2 - second.2, normal⟫_ℝ ≤ 0
    dsimp only [normal]
    rw [real_inner_smul_right]
    change ⟪first.2 - second.2,
      first.1 - second.1 + query • (first.2 - second.2)⟫_ℝ < 0 at incoming
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr positive.le) incoming.le

private theorem velocity_ne_of_strict (first second : PhasePoint d) (query : ℝ)
    (incoming : query ∈ definition73IncomingTimes
      (first.1 - second.1) (first.2 - second.2)) :
    velocity first ≠ velocity second := by
  intro equal
  change first.2 = second.2 at equal
  change ⟪first.2 - second.2,
    first.1 - second.1 + query • (first.2 - second.2)⟫_ℝ < 0 at incoming
  have zero : first.2 - second.2 = 0 := sub_eq_zero.mpr equal
  rw [zero, inner_zero_left] at incoming
  exact (lt_irrefl (0 : ℝ)) incoming

private theorem measurableSet_qualified_at_reader (epsilon : ℝ) (tau : PositiveLayerWidth)
    (reader : Definition73AllEdgeRealAssociatedVariables d source.incidence → ℝ≥0)
    (readerMeasurable : Measurable reader) :
    MeasurableSet {state | qualifiedContactAt source edges epsilon tau state (reader state)} := by
  have queryMeasurable : Measurable (fun state => (reader state : ℝ)) :=
    readerMeasurable.coe_nnreal_real
  have clockMeasurable (atom : source.incidence.Atom) :
      Measurable (fun state : Definition73AllEdgeRealAssociatedVariables d source.incidence =>
        state.2 atom) := (measurable_pi_apply atom).comp measurable_snd
  have cells : MeasurableSet {state | ∀ i,
      reader state ∈ definition73EdgeTimeCell state.2 (edges i)} := by
    change MeasurableSet {state : Definition73AllEdgeRealAssociatedVariables d source.incidence | ∀ i,
      (∀ atom, source.incidence.EdgeAtAtomOnSide atom .top (edges i) →
        state.2 atom < (reader state : ℝ)) ∧
      (∀ atom, source.incidence.EdgeAtAtomOnSide atom .bottom (edges i) →
        (reader state : ℝ) ≤ state.2 atom)}
    simp only [ofPred_forall, ofPred_and]
    exact MeasurableSet.iInter fun i =>
      (MeasurableSet.iInter fun atom => MeasurableSet.iInter fun _ =>
        measurableSet_lt (clockMeasurable atom) queryMeasurable).inter
      (MeasurableSet.iInter fun atom => MeasurableSet.iInter fun _ =>
        measurableSet_le queryMeasurable (clockMeasurable atom))
  have upper : MeasurableSet {state | ∀ i atom,
      source.incidence.EdgeAtAtomOnSide atom .bottom (edges i) →
        (reader state : ℝ) < state.2 atom} := by
    simp only [ofPred_forall]
    exact MeasurableSet.iInter fun _ => MeasurableSet.iInter fun atom =>
      MeasurableSet.iInter fun _ => measurableSet_lt queryMeasurable (clockMeasurable atom)
  have incoming : MeasurableSet {state : Definition73AllEdgeRealAssociatedVariables d source.incidence |
      (reader state : ℝ) ∈ definition73IncomingTimes
        ((state.1 (edges 0)).1 - (state.1 (edges 1)).1)
        ((state.1 (edges 0)).2 - (state.1 (edges 1)).2)} := by
    change MeasurableSet {state : Definition73AllEdgeRealAssociatedVariables d source.incidence |
      ⟪(state.1 (edges 0)).2 - (state.1 (edges 1)).2,
        (state.1 (edges 0)).1 - (state.1 (edges 1)).1 +
          (reader state : ℝ) • ((state.1 (edges 0)).2 - (state.1 (edges 1)).2)⟫_ℝ < 0}
    apply measurableSet_lt
    · fun_prop
    · exact measurable_const
  have radius : MeasurableSet {state : Definition73AllEdgeRealAssociatedVariables d source.incidence |
      ‖(state.1 (edges 0)).1 - (state.1 (edges 1)).1 +
        (reader state : ℝ) • ((state.1 (edges 0)).2 - (state.1 (edges 1)).2)‖ = epsilon} := by
    apply measurableSet_eq_fun
    · fun_prop
    · exact measurable_const
  exact (((measurableSet_lt measurable_const queryMeasurable).inter
    (measurableSet_lt queryMeasurable measurable_const)).inter
      (cells.inter (upper.inter (incoming.inter radius))))

private theorem measurableSet_qualifiedContactRootEvent (sourceWellFormed : source.WellFormed)
    (hd : 2 ≤ d) (epsilon : ℝ) (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (root : {line : source.incidence.Line // source.layers.IsRootLine line})
    (test : Set (PhasePoint d)) (testMeasurable : MeasurableSet test) :
    MeasurableSet (qualifiedContactRootEvent source edges sourceWellFormed epsilon tau root test) := by
  obtain ⟨reader, readerMeasurable, readerRead⟩ :=
    HardSphere.exists_measurable_affinePrecollision_time hd positive
  let query := fun state : Definition73AllEdgeRealAssociatedVariables d source.incidence =>
    reader (state.1 (edges 0), state.1 (edges 1))
  have queryMeasurable : Measurable query :=
    readerMeasurable.comp (((measurable_pi_apply (edges 0)).comp measurable_fst).prodMk
      ((measurable_pi_apply (edges 1)).comp measurable_fst))
  have contact : {state : Definition73AllEdgeRealAssociatedVariables d source.incidence |
      ∃ time, qualifiedContactAt source edges epsilon tau state time} =
      {state | qualifiedContactAt source edges epsilon tau state (query state)} := by
    ext state
    constructor
    · rintro ⟨time, qualified⟩
      have same : query state = time := readerRead _ _ time
        (velocity_ne_of_strict _ _ _ qualified.2.2.2.1)
        (freePrecollisional_of_strict epsilon positive _ _ _
          qualified.2.2.2.1 qualified.2.2.2.2)
      change qualifiedContactAt source edges epsilon tau state (query state)
      rw [same]
      exact qualified
    · exact fun qualified => ⟨query state, qualified⟩
  have rootMeasurable : MeasurableSet
      {state : Definition73AllEdgeRealAssociatedVariables d source.incidence |
        Kinetic.freeTransport (((source.layers.bounds.top).1 : ℝ) * (tau.1 : ℝ))
          (state.1 (sourceWellFormed.lineEndWellFormed.topEndOf root.1).1) ∈ test} :=
    testMeasurable.preimage
      ((Kinetic.measurable_freeTransport _).comp
        ((measurable_pi_apply (sourceWellFormed.lineEndWellFormed.topEndOf root.1).1).comp
          measurable_fst))
  have contactMeasurable : MeasurableSet
      {state : Definition73AllEdgeRealAssociatedVariables d source.incidence |
        ∃ time, qualifiedContactAt source edges epsilon tau state time} := by
    rw [contact]
    exact measurableSet_qualified_at_reader source edges epsilon tau query queryMeasurable
  exact ((measurableSet_definition73RealAssociatedTimeDomain source.layers tau).preimage
    measurable_snd).inter (rootMeasurable.inter contactMeasurable)

private theorem measurableSet_expandedDomainRootEvent (sourceWellFormed : source.WellFormed)
    (linkFree : source.incidence.linkCount = 0) (different : edges 0 ≠ edges 1)
    (tau : PositiveLayerWidth)
    (root : {line : source.incidence.Line // source.layers.IsRootLine line})
    (test : Set (PhasePoint d)) (testMeasurable : MeasurableSet test) :
    MeasurableSet (expandedDomainRootEvent source edges sourceWellFormed linkFree
      different tau root test) :=
  ((measurableSet_definition73RealAssociatedTimeDomain
    (ActualContactOInsertion.data source edges linkFree).layers tau).preimage measurable_snd).inter
      (testMeasurable.preimage ((Kinetic.measurable_freeTransport _).comp
        ((measurable_pi_apply ((ActualContactOInsertion.topEndEquiv source edges
          sourceWellFormed.linePathWellFormed different)
            (sourceWellFormed.lineEndWellFormed.topEndOf root.1)).1).comp measurable_fst)))

/-- The source qualified-contact bottoms have genuine expanded regular
extensions in the whole domain with the same original physical root test. -/
theorem regularExtensionBottomSet_contact_subset
    (sourceWellFormed : source.WellFormed) (full : source.IsFull)
    (linkFree : source.incidence.linkCount = 0)
    (singleLayer : source.layers.bounds.ellLo = source.layers.bounds.ellHi)
    (different : edges 0 ≠ edges 1)
    (original : source.incidence.Definition73AtomBranchPresentationFamily)
    (expanded : (ActualContactOInsertion.raw source edges).Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) (tau : PositiveLayerWidth)
    (root : {line : source.incidence.Line // source.layers.IsRootLine line})
    (test : Set (PhasePoint d)) :
    bottomPhaseEquiv source edges sourceWellFormed different d ''
      definition73RegularExtensionBottomSet original epsilon
        (qualifiedContactRootEvent source edges sourceWellFormed epsilon tau root test) ⊆
    definition73RegularExtensionBottomSet expanded epsilon
      (expandedDomainRootEvent source edges sourceWellFormed linkFree different tau root test) := by
  rintro _ ⟨bottom, ⟨state, bottomRead, regular, domain, rootTest, query, qualified⟩, rfl⟩
  obtain ⟨actual, actualRegular, actualDomain, actualBottom, actualTop⟩ :=
    ActualContactORegularState.regular_extension source edges sourceWellFormed full
      linkFree singleLayer different state query domain.2 qualified.2.1 qualified.2.2.1
      original expanded epsilon tau regular qualified.2.2.2.1 qualified.2.2.2.2
      domain qualified.1
  refine ⟨actual, ?_, actualRegular, actualDomain, ?_⟩
  · funext edge
    rw [bottomPhaseEquiv_apply]
    have read := actualBottom edge
    change actual.1 edge.1 = state.1
      ((ActualContactOInsertion.bottomEndEquiv source edges
        sourceWellFormed.linePathWellFormed different).symm edge).1 at read
    exact read.trans (congrFun bottomRead
      ((ActualContactOInsertion.bottomEndEquiv source edges
        sourceWellFormed.linePathWellFormed different).symm edge))
  · let top := sourceWellFormed.lineEndWellFormed.topEndOf root.1
    have read := actualTop ((ActualContactOInsertion.topEndEquiv source edges
      sourceWellFormed.linePathWellFormed different) top)
    change actual.1 ((ActualContactOInsertion.topEndEquiv source edges
      sourceWellFormed.linePathWellFormed different) top).1 =
        state.1 ((ActualContactOInsertion.topEndEquiv source edges
          sourceWellFormed.linePathWellFormed different).symm
            ((ActualContactOInsertion.topEndEquiv source edges
              sourceWellFormed.linePathWellFormed different) top)).1 at read
    rw [Equiv.symm_apply_apply] at read
    change Kinetic.freeTransport _
      (actual.1 ((ActualContactOInsertion.topEndEquiv source edges
        sourceWellFormed.linePathWellFormed different) top).1) ∈ test
    rw [read]
    exact rootTest

private theorem schedule_parentAcyclic {raw : RawIncidence}
    (schedule : raw.Definition73AtomLinearization) : raw.ParentAcyclic := by
  intro atom cycle
  change raw.Precedes atom atom at cycle
  exact (lt_irrefl (schedule.indexOf atom)) (schedule.indexOf_lt_of_precedes cycle)

private theorem bottomWeight_integral_eq {raw : RawIncidence}
    (schedule : raw.Definition73AtomLinearization) (path : raw.LinePathWellFormed)
    (presentations : raw.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (states : Set (Definition73AllEdgeRealAssociatedVariables d raw))
    (statesMeasurable : MeasurableSet states)
    (weight : Definition73BottomEndPhaseConfiguration d raw → ℝ≥0∞)
    (weightMeasurable : Measurable weight) :
    (∫⁻ state in states, weight (definition73BottomEndPhaseRestriction state.1)
      ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) =
    ∫⁻ bottom in definition73RegularExtensionBottomSet presentations epsilon states,
      weight bottom ∂(volume : Measure (Definition73BottomEndPhaseConfiguration d raw)) := by
  have law := schedule.setLIntegral_definition73ScheduledRegularJointMeasure_bottomWeight
    path presentations epsilon states statesMeasurable weight weightMeasurable
  have same : Fintype.ofFinite raw.BottomEnd = Subtype.fintype raw.IsBottomEnd :=
    Subsingleton.elim _ _
  rw [same] at law
  exact law

/-- The genuine joint-bottom law and ordinary-volume change of variables
give the qualified-contact weighted comparison. No inverse deletion
domination is used, and infinite nonnegative weights are allowed. -/
theorem weighted_scheduledRegularJoint_majorant
    (sourceWellFormed : source.WellFormed) (full : source.IsFull)
    (linkFree : source.incidence.linkCount = 0)
    (singleLayer : source.layers.bounds.ellLo = source.layers.bounds.ellHi)
    (different : edges 0 ≠ edges 1)
    (originalSchedule : source.incidence.Definition73AtomLinearization)
    (expandedSchedule : (ActualContactOInsertion.raw source edges).Definition73AtomLinearization)
    (original : source.incidence.Definition73AtomBranchPresentationFamily)
    (expanded : (ActualContactOInsertion.raw source edges).Definition73AtomBranchPresentationFamily)
    (hd : 2 ≤ d) (epsilon : ℝ) (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (root : {line : source.incidence.Line // source.layers.IsRootLine line})
    (test : Set (PhasePoint d)) (testMeasurable : MeasurableSet test)
    (weight : Definition73BottomEndPhaseConfiguration d source.incidence → ℝ≥0∞)
    (weightMeasurable : Measurable weight) :
    (∫⁻ state in qualifiedContactRootEvent source edges sourceWellFormed epsilon tau root test,
      weight (definition73BottomEndPhaseRestriction state.1)
      ∂originalSchedule.definition73ScheduledRegularJointMeasure original epsilon) ≤
    ∫⁻ state in expandedDomainRootEvent source edges sourceWellFormed linkFree different tau root test,
      weight ((bottomPhaseEquiv source edges sourceWellFormed different d).symm
        (definition73BottomEndPhaseRestriction state.1))
      ∂expandedSchedule.definition73ScheduledRegularJointMeasure expanded epsilon := by
  let beta := bottomPhaseEquiv source edges sourceWellFormed different d
  let contact := qualifiedContactRootEvent source edges sourceWellFormed epsilon tau root test
  let target := expandedDomainRootEvent source edges sourceWellFormed linkFree different tau root test
  have contactMeasurable : MeasurableSet contact :=
    measurableSet_qualifiedContactRootEvent source edges sourceWellFormed hd epsilon positive
      tau root test testMeasurable
  have targetMeasurable : MeasurableSet target :=
    measurableSet_expandedDomainRootEvent source edges sourceWellFormed linkFree different
      tau root test testMeasurable
  have targetPath := ActualContactOInsertion.linePathWellFormed source edges
    sourceWellFormed.linePathWellFormed different (schedule_parentAcyclic expandedSchedule)
  have betaPreserving : MeasurePreserving beta volume volume :=
    bottomPhaseEquiv_preserving source edges sourceWellFormed different
  have subset := regularExtensionBottomSet_contact_subset source edges sourceWellFormed full
    linkFree singleLayer different original expanded epsilon tau root test
  calc
    _ = ∫⁻ bottom in definition73RegularExtensionBottomSet original epsilon contact,
        weight bottom ∂volume :=
      bottomWeight_integral_eq originalSchedule sourceWellFormed.linePathWellFormed
        original epsilon contact contactMeasurable weight weightMeasurable
    _ = ∫⁻ bottom in beta '' definition73RegularExtensionBottomSet original epsilon contact,
        weight (beta.symm bottom) ∂volume := by
      simpa only [MeasurableEquiv.symm_apply_apply] using
        betaPreserving.setLIntegral_comp_emb
          beta.measurableEmbedding (fun bottom => weight (beta.symm bottom))
          (definition73RegularExtensionBottomSet original epsilon contact)
    _ ≤ ∫⁻ bottom in definition73RegularExtensionBottomSet expanded epsilon target,
        weight (beta.symm bottom) ∂volume := lintegral_mono_set subset
    _ = _ := (bottomWeight_integral_eq expandedSchedule targetPath expanded epsilon
      target targetMeasurable (fun bottom => weight (beta.symm bottom))
        (weightMeasurable.comp beta.symm.measurable)).symm

private def bottomMagnitude (tau : PositiveLayerWidth) (g : PhasePoint d → ℝ)
    (bottom : Definition73BottomEndPhaseConfiguration d source.incidence) : ℝ≥0∞ :=
  ENNReal.ofReal |∏ edge : source.incidence.BottomEnd,
    g (Kinetic.freeTransport (((source.layers.bounds.ellLo : ℝ) - 1) * (tau.1 : ℝ))
      (bottom edge))|

private theorem bottomMagnitude_measurable (tau : PositiveLayerWidth)
    (g : PhasePoint d → ℝ) (gMeasurable : Measurable g) :
    Measurable (bottomMagnitude source tau g) := by
  unfold bottomMagnitude
  apply Measurable.ennreal_ofReal
  apply Measurable.abs
  apply Finset.measurable_prod
  intro edge _
  exact gMeasurable.comp (by unfold Kinetic.freeTransport; fun_prop)

private theorem inputQ_magnitude_eq_bottom (tau : PositiveLayerWidth)
    (g : PhasePoint d → ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d source.incidence)
    (domain : state.2 ∈ definition73RealAssociatedTimeDomain source.layers tau) :
    ENNReal.ofReal |source.section14InputQ tau g state| =
      bottomMagnitude source tau g (definition73BottomEndPhaseRestriction state.1) := by
  unfold MoleculeData.section14InputQ bottomMagnitude
  rw [ite_eq_left domain]
  rfl

private theorem bottomMagnitude_transport (sourceWellFormed : source.WellFormed)
    (linkFree : source.incidence.linkCount = 0) (different : edges 0 ≠ edges 1)
    (tau : PositiveLayerWidth) (g : PhasePoint d → ℝ)
    (bottom : Definition73BottomEndPhaseConfiguration d (ActualContactOInsertion.raw source edges)) :
    bottomMagnitude source tau g
      ((bottomPhaseEquiv source edges sourceWellFormed different d).symm bottom) =
    bottomMagnitude (ActualContactOInsertion.data source edges linkFree) tau g bottom := by
  let ends := ActualContactOInsertion.bottomEndEquiv source edges
    sourceWellFormed.linePathWellFormed different
  unfold bottomMagnitude
  apply congrArg ENNReal.ofReal
  apply congrArg abs
  change (∏ edge : source.incidence.BottomEnd,
    g (Kinetic.freeTransport (((source.layers.bounds.ellLo : ℝ) - 1) * (tau.1 : ℝ))
      (((bottomPhaseEquiv source edges sourceWellFormed different d).symm bottom) edge))) =
    ∏ edge : (ActualContactOInsertion.raw source edges).BottomEnd,
      g (Kinetic.freeTransport (((source.layers.bounds.ellLo : ℝ) - 1) * (tau.1 : ℝ))
        (bottom edge))
  calc
    _ = ∏ edge : source.incidence.BottomEnd,
        g (Kinetic.freeTransport (((source.layers.bounds.ellLo : ℝ) - 1) * (tau.1 : ℝ))
          (bottom (ends edge))) := by
      apply Finset.prod_congr rfl
      intro edge _
      rfl
    _ = _ := ends.prod_comp (fun edge =>
      g (Kinetic.freeTransport (((source.layers.bounds.ellLo : ℝ) - 1) * (tau.1 : ℝ))
        (bottom edge)))

private theorem epsilonFactor_eq (linkFree : source.incidence.linkCount = 0)
    (epsilon : ℝ) :
    associatedIntegralEpsilonFactor d (ActualContactOInsertion.data source edges linkFree) epsilon =
      associatedIntegralEpsilonFactor d source epsilon := rfl

/-- The literal whole-Q magnitude, all original bottoms and the original
physical root test obey the comparison with exactly one epsilon prefactor.
The new O changes neither the particle carrier nor the nonroot exponent. -/
theorem wholeQ_scheduledRegularJoint_majorant
    (sourceWellFormed : source.WellFormed) (full : source.IsFull)
    (linkFree : source.incidence.linkCount = 0)
    (singleLayer : source.layers.bounds.ellLo = source.layers.bounds.ellHi)
    (different : edges 0 ≠ edges 1)
    (originalSchedule : source.incidence.Definition73AtomLinearization)
    (expandedSchedule : (ActualContactOInsertion.raw source edges).Definition73AtomLinearization)
    (original : source.incidence.Definition73AtomBranchPresentationFamily)
    (expanded : (ActualContactOInsertion.raw source edges).Definition73AtomBranchPresentationFamily)
    (hd : 2 ≤ d) (epsilon : ℝ) (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (root : {line : source.incidence.Line // source.layers.IsRootLine line})
    (test : Set (PhasePoint d)) (testMeasurable : MeasurableSet test)
    (g : PhasePoint d → ℝ) (gMeasurable : Measurable g) :
    ENNReal.ofReal (associatedIntegralEpsilonFactor d source epsilon) *
      (∫⁻ state in qualifiedContactRootEvent source edges sourceWellFormed epsilon tau root test,
        ENNReal.ofReal |source.section14InputQ tau g state|
        ∂originalSchedule.definition73ScheduledRegularJointMeasure original epsilon) ≤
    ENNReal.ofReal (associatedIntegralEpsilonFactor d
      (ActualContactOInsertion.data source edges linkFree) epsilon) *
      ∫⁻ state in expandedDomainRootEvent source edges sourceWellFormed linkFree different tau root test,
        ENNReal.ofReal |(ActualContactOInsertion.data source edges linkFree).section14InputQ tau g state|
        ∂expandedSchedule.definition73ScheduledRegularJointMeasure expanded epsilon := by
  have contactMeasurable := measurableSet_qualifiedContactRootEvent source edges sourceWellFormed
    hd epsilon positive tau root test testMeasurable
  have targetMeasurable := measurableSet_expandedDomainRootEvent source edges sourceWellFormed
    linkFree different tau root test testMeasurable
  have sourceRead :
      (∫⁻ state in qualifiedContactRootEvent source edges sourceWellFormed epsilon tau root test,
        bottomMagnitude source tau g (definition73BottomEndPhaseRestriction state.1)
        ∂originalSchedule.definition73ScheduledRegularJointMeasure original epsilon) =
      ∫⁻ state in qualifiedContactRootEvent source edges sourceWellFormed epsilon tau root test,
        ENNReal.ofReal |source.section14InputQ tau g state|
        ∂originalSchedule.definition73ScheduledRegularJointMeasure original epsilon := by
    apply setLIntegral_congr_fun contactMeasurable
    intro state member
    exact (inputQ_magnitude_eq_bottom source tau g state member.1).symm
  have targetRead :
      (∫⁻ state in expandedDomainRootEvent source edges sourceWellFormed linkFree different tau root test,
        bottomMagnitude source tau g
          ((bottomPhaseEquiv source edges sourceWellFormed different d).symm
            (definition73BottomEndPhaseRestriction state.1))
        ∂expandedSchedule.definition73ScheduledRegularJointMeasure expanded epsilon) =
      ∫⁻ state in expandedDomainRootEvent source edges sourceWellFormed linkFree different tau root test,
        ENNReal.ofReal |(ActualContactOInsertion.data source edges linkFree).section14InputQ tau g state|
        ∂expandedSchedule.definition73ScheduledRegularJointMeasure expanded epsilon := by
    apply setLIntegral_congr_fun targetMeasurable
    intro state member
    change bottomMagnitude source tau g
      ((bottomPhaseEquiv source edges sourceWellFormed different d).symm
        (definition73BottomEndPhaseRestriction state.1)) =
      ENNReal.ofReal |(ActualContactOInsertion.data source edges linkFree).section14InputQ tau g state|
    exact (bottomMagnitude_transport source edges sourceWellFormed linkFree different tau g
      (definition73BottomEndPhaseRestriction state.1)).trans
      (inputQ_magnitude_eq_bottom (ActualContactOInsertion.data source edges linkFree)
        tau g state member.1).symm
  have bound := weighted_scheduledRegularJoint_majorant source edges sourceWellFormed full
    linkFree singleLayer different originalSchedule expandedSchedule original expanded hd epsilon positive
    tau root test testMeasurable (bottomMagnitude source tau g)
      (bottomMagnitude_measurable source tau g gMeasurable)
  rw [sourceRead, targetRead] at bound
  rw [epsilonFactor_eq source edges linkFree epsilon]
  exact mul_le_mul_right bound _

/-- A qualified source contact itself produces the expanded factory WF
and schedule. If the event is empty its source contribution is zero, so
no schedule is invented for an inadmissible cyclic raw expansion. -/
theorem wholeQ_majorant_or_zero
    (sourceWellFormed : source.WellFormed) (full : source.IsFull)
    (linkFree : source.incidence.linkCount = 0)
    (singleLayer : source.layers.bounds.ellLo = source.layers.bounds.ellHi)
    (different : edges 0 ≠ edges 1)
    (originalSchedule : source.incidence.Definition73AtomLinearization)
    (original : source.incidence.Definition73AtomBranchPresentationFamily)
    (expanded : (ActualContactOInsertion.raw source edges).Definition73AtomBranchPresentationFamily)
    (hd : 2 ≤ d) (epsilon : ℝ) (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (root : {line : source.incidence.Line // source.layers.IsRootLine line})
    (test : Set (PhasePoint d)) (testMeasurable : MeasurableSet test)
    (g : PhasePoint d → ℝ) (gMeasurable : Measurable g) :
    (∫⁻ state in qualifiedContactRootEvent source edges sourceWellFormed epsilon tau root test,
      ENNReal.ofReal |source.section14InputQ tau g state|
      ∂originalSchedule.definition73ScheduledRegularJointMeasure original epsilon) = 0 ∨
    (qualifiedContactRootEvent source edges sourceWellFormed epsilon tau root test).Nonempty ∧
    ∃ expandedWellFormed : (ActualContactOInsertion.data source edges linkFree).WellFormed,
      ENNReal.ofReal (associatedIntegralEpsilonFactor d source epsilon) *
        (∫⁻ state in qualifiedContactRootEvent source edges sourceWellFormed epsilon tau root test,
          ENNReal.ofReal |source.section14InputQ tau g state|
          ∂originalSchedule.definition73ScheduledRegularJointMeasure original epsilon) ≤
      ENNReal.ofReal (associatedIntegralEpsilonFactor d
        (ActualContactOInsertion.data source edges linkFree) epsilon) *
        ∫⁻ state in expandedDomainRootEvent source edges sourceWellFormed linkFree different tau root test,
          ENNReal.ofReal |(ActualContactOInsertion.data source edges linkFree).section14InputQ tau g state|
          ∂expandedWellFormed.parentAcyclic.definition73AtomLinearization.definition73ScheduledRegularJointMeasure
            expanded epsilon := by
  by_cases empty : qualifiedContactRootEvent source edges sourceWellFormed epsilon tau root test = ∅
  · left
    rw [empty]
    simp only [Measure.restrict_empty, lintegral_zero_measure]
  · right
    have nonempty : (qualifiedContactRootEvent source edges sourceWellFormed epsilon tau root test).Nonempty :=
      Set.nonempty_iff_ne_empty.mpr empty
    refine ⟨nonempty, ?_⟩
    obtain ⟨state, domain, _rootTest, query, qualified⟩ := nonempty
    let expandedWellFormed := ActualContactOInsertion.wellFormed source edges sourceWellFormed
      linkFree singleLayer different state.2 query domain.2 qualified.2.1 qualified.2.2.1
    refine ⟨expandedWellFormed, ?_⟩
    exact wholeQ_scheduledRegularJoint_majorant source edges sourceWellFormed full linkFree
      singleLayer different originalSchedule expandedWellFormed.parentAcyclic.definition73AtomLinearization
      original expanded hd epsilon positive tau root test testMeasurable g gMeasurable

end

end Boltzmann.Molecule.ActualContactORegularExtensionMajorant
