module

public import Boltzmann.Molecule.ActualODeletionPrefixClockBlock
public import Boltzmann.Molecule.ActualSingletonClockReadback

/-!
# Actual incoming-contact reconstruction of deleted clocks

The measurable inverse of the strict incoming radius map determines the
deleted time.  The independent radial law, weighted by its original single
flux, is exactly the Dirac mass at this time when contact exists and zero
otherwise.  Consequently restoration evaluates the SAME arbitrary original
observable at a deterministic reconstruction, with a contact indicator.
No event descent or constancy in a deleted clock is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualODeletionContactReconstruction

open Classical MeasureTheory ProbabilityTheory
open ActualODeletionPrefixClockBlock ActualODeletionZeroExpansion
open ActualSingletonClockReadback HistoricalClockProduct OverlapClockKernel
open scoped ENNReal InnerProductSpace

noncomputable section

private abbrev IncomingDomain (d : ℕ) :=
  {p : (Velocity d × Velocity d) × ℝ //
    p.2 ∈ definition73IncomingTimes p.1.1 p.1.2}

private def incomingRadius (d : ℕ) : IncomingDomain d → (Velocity d × Velocity d) × ℝ :=
  fun p => (p.1.1, ‖p.1.1.1 + p.1.2 • p.1.1.2‖)

private theorem measurableEmbedding_incomingRadius (d : ℕ) :
    MeasurableEmbedding (incomingRadius d) :=
  measurableEmbedding_definition73JointIncomingRadius d

private def relativeParameters (d : ℕ)
    (input : ℝ × (PhasePoint d × PhasePoint d)) : (Velocity d × Velocity d) × ℝ :=
  ((input.2.1.1 - input.2.2.1, input.2.1.2 - input.2.2.2), input.1)

private theorem measurable_relativeParameters (d : ℕ) :
    Measurable (relativeParameters d) := by
  unfold relativeParameters
  fun_prop

/-- Exactly the strict incoming contact fibers of the original radial law. -/
def incomingContactSupport (d : ℕ) : Set (ℝ × (PhasePoint d × PhasePoint d)) :=
  relativeParameters d ⁻¹' Set.range (incomingRadius d)

theorem measurableSet_incomingContactSupport (d : ℕ) :
    MeasurableSet (incomingContactSupport d) :=
  (measurableEmbedding_incomingRadius d).measurableSet_range.preimage
    (measurable_relativeParameters d)

theorem mem_incomingContactSupport_iff {d : ℕ} (epsilon : ℝ)
    (incoming : PhasePoint d × PhasePoint d) :
    (epsilon, incoming) ∈ incomingContactSupport d ↔
      ∃ time ∈ definition73IncomingTimes (incoming.1.1 - incoming.2.1)
        (incoming.1.2 - incoming.2.2),
        ‖incoming.1.1 - incoming.2.1 + time • (incoming.1.2 - incoming.2.2)‖ = epsilon := by
  constructor
  · rintro ⟨point, hpoint⟩
    have parameters := congrArg Prod.fst hpoint
    have radius := congrArg Prod.snd hpoint
    change point.1.1 =
      (incoming.1.1 - incoming.2.1, incoming.1.2 - incoming.2.2) at parameters
    have hposition := congrArg Prod.fst parameters
    have hvelocity := congrArg Prod.snd parameters
    change point.1.1.1 = incoming.1.1 - incoming.2.1 at hposition
    change point.1.1.2 = incoming.1.2 - incoming.2.2 at hvelocity
    refine ⟨point.1.2, ?_, ?_⟩
    · simpa only [hposition, hvelocity] using point.2
    · change ‖point.1.1.1 + point.1.2 • point.1.1.2‖ = epsilon at radius
      simpa only [hposition, hvelocity] using radius
  · rintro ⟨time, hincoming, hcontact⟩
    exact ⟨⟨((incoming.1.1 - incoming.2.1, incoming.1.2 - incoming.2.2), time),
      hincoming⟩, Prod.ext rfl hcontact⟩

/-- The genuine incoming contact time, totalized by zero only off contact.
The value on the support is fixed by the injective radius map. -/
def incomingContactTime (d : ℕ) (input : ℝ × (PhasePoint d × PhasePoint d)) : ℝ :=
  Function.extend (incomingRadius d) (fun point => point.1.2) (fun _ => 0)
    (relativeParameters d input)

theorem measurable_incomingContactTime (d : ℕ) :
    Measurable (incomingContactTime d) :=
  ((measurableEmbedding_incomingRadius d).measurable_extend
    (by fun_prop) measurable_const).comp (measurable_relativeParameters d)

theorem incomingContactTime_of_contact {d : ℕ}
    (incoming : PhasePoint d × PhasePoint d) {epsilon time : ℝ}
    (hincoming : time ∈ definition73IncomingTimes (incoming.1.1 - incoming.2.1)
      (incoming.1.2 - incoming.2.2))
    (hcontact : ‖incoming.1.1 - incoming.2.1 +
      time • (incoming.1.2 - incoming.2.2)‖ = epsilon) :
    incomingContactTime d (epsilon, incoming) = time := by
  let point : IncomingDomain d :=
    ⟨((incoming.1.1 - incoming.2.1, incoming.1.2 - incoming.2.2), time), hincoming⟩
  have hpoint : incomingRadius d point = relativeParameters d (epsilon, incoming) :=
    Prod.ext rfl hcontact
  unfold incomingContactTime
  rw [← hpoint]
  exact (measurableEmbedding_incomingRadius d).injective.extend_apply _ _ point

/-- Exact original clock fiber at any actual strict incoming contact. -/
theorem overlapClockKernel_eq_dirac_of_contact {d : ℕ}
    (incoming : PhasePoint d × PhasePoint d) {epsilon time : ℝ}
    (hincoming : time ∈ definition73IncomingTimes (incoming.1.1 - incoming.2.1)
      (incoming.1.2 - incoming.2.2))
    (hcontact : ‖incoming.1.1 - incoming.2.1 +
      time • (incoming.1.2 - incoming.2.2)‖ = epsilon) :
    overlapClockKernel d (epsilon, incoming) = Measure.dirac time := by
  have hnonzero : incoming.1.1 - incoming.2.1 +
      time • (incoming.1.2 - incoming.2.2) ≠ 0 := by
    intro hzero
    have hnegative := hincoming
    simp [definition73IncomingTimes, hzero] at hnegative
  have hflux :
      0 < definition73RadialFlux (incoming.1.1 - incoming.2.1)
        (incoming.1.2 - incoming.2.2) time ∧
      definition73RadialFlux (incoming.1.1 - incoming.2.1)
        (incoming.1.2 - incoming.2.2) time ≠ ⊤ := by
    have hnegative := div_neg_of_neg_of_pos hincoming (norm_pos_iff.mpr hnonzero)
    simp only [definition73RadialFlux, min_eq_left hnegative.le]
    exact ⟨ENNReal.ofReal_pos.mpr (neg_pos.mpr hnegative), ENNReal.ofReal_ne_top⟩
  rw [overlapClockKernel_apply,
    definition73RadialTimeMeasure_eq_invFlux_dirac hincoming hcontact,
    withDensity_smul_measure, dirac_withDensity,
    ← definition73RadialFlux_eq_incomingFlux_at_contact (time, incoming) hcontact,
    smul_smul, ENNReal.inv_mul_cancel hflux.1.ne' hflux.2, one_smul]

/-- Off the actual contact support the original clock law is zero. -/
theorem overlapClockKernel_eq_zero_of_not_contact {d : ℕ} (epsilon : ℝ)
    (incoming : PhasePoint d × PhasePoint d)
    (hnot : (epsilon, incoming) ∉ incomingContactSupport d) :
    overlapClockKernel d (epsilon, incoming) = 0 := by
  have hnone := (not_congr (mem_incomingContactSupport_iff epsilon incoming)).mp hnot
  rw [overlapClockKernel_apply,
    definition73RadialTimeMeasure_eq_zero _ _ _ hnone]
  simp

/-- Arbitrary complete clock dependence is evaluated at its actual contact
time; no measurability hypothesis on this single fiber test is necessary. -/
theorem lintegral_overlapClockKernel_eq_contact_indicator {d : ℕ}
    (epsilon : ℝ) (incoming : PhasePoint d × PhasePoint d) (Q : ℝ → ℝ≥0∞) :
    (∫⁻ time, Q time ∂overlapClockKernel d (epsilon, incoming)) =
      if (epsilon, incoming) ∈ incomingContactSupport d
      then Q (incomingContactTime d (epsilon, incoming)) else 0 := by
  by_cases hcontact : (epsilon, incoming) ∈ incomingContactSupport d
  · obtain ⟨time, hincoming, hradius⟩ :=
      (mem_incomingContactSupport_iff epsilon incoming).mp hcontact
    rw [ite_eq_left hcontact, overlapClockKernel_eq_dirac_of_contact incoming hincoming hradius,
      lintegral_dirac, incomingContactTime_of_contact incoming hincoming hradius]
  · rw [ite_eq_right hcontact, overlapClockKernel_eq_zero_of_not_contact epsilon incoming hcontact,
      lintegral_zero_measure]

variable {source target : MoleculeData} {d : ℕ}

private def deletedIncoming (deletion : ODeletion source target)
    (presentations : source.incidence.Definition73AtomBranchPresentationFamily)
    (state : Definition73AllEdgeRealAssociatedVariables d target.incidence) :
    PhasePoint d × PhasePoint d :=
  (presentations deletion.site.atom).incomingPhasePair (zeroExpansion deletion state).1

private theorem measurable_deletedIncoming (deletion : ODeletion source target)
    (presentations : source.incidence.Definition73AtomBranchPresentationFamily) :
    Measurable (deletedIncoming (d := d) deletion presentations) :=
  (presentations deletion.site.atom).measurable_incomingPhasePair.comp
    (measurable_zeroExpansion deletion).fst

/-- Target states where the one genuinely removed incoming contact exists. -/
def deletionContactSupport (deletion : ODeletion source target)
    (presentations : source.incidence.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) : Set (Definition73AllEdgeRealAssociatedVariables d target.incidence) :=
  (fun state => (epsilon, deletedIncoming deletion presentations state)) ⁻¹'
    incomingContactSupport d

theorem measurableSet_deletionContactSupport (deletion : ODeletion source target)
    (presentations : source.incidence.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) :
    MeasurableSet (deletionContactSupport (d := d) deletion presentations epsilon) :=
  (measurableSet_incomingContactSupport d).preimage
    (measurable_const.prodMk (measurable_deletedIncoming deletion presentations))

/-- Restore every original phase via the certified edge map, retain every
remaining clock, and restore the removed time by its actual incoming contact. -/
def contactExpansion (deletion : ODeletion source target)
    (presentations : source.incidence.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) (state : Definition73AllEdgeRealAssociatedVariables d target.incidence) :
    Definition73AllEdgeRealAssociatedVariables d source.incidence :=
  ((zeroExpansion deletion state).1,
    Function.update (zeroExpansion deletion state).2 deletion.site.atom
      (incomingContactTime d (epsilon, deletedIncoming deletion presentations state)))

theorem measurable_contactExpansion (deletion : ODeletion source target)
    (presentations : source.incidence.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) :
    Measurable (contactExpansion (d := d) deletion presentations epsilon) := by
  unfold contactExpansion
  apply (measurable_zeroExpansion deletion).fst.prodMk
  apply Measurable.of_eval
  intro atom
  by_cases heq : atom = deletion.site.atom
  · subst atom
    simp only [Function.update_self]
    exact (measurable_incomingContactTime d).comp
      (measurable_const.prodMk (measurable_deletedIncoming deletion presentations))
  · simp only [Function.update_of_ne heq]
    exact (measurable_pi_apply atom).comp (measurable_zeroExpansion deletion).snd

theorem contactExpansion_phase (deletion : ODeletion source target)
    (presentations : source.incidence.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) (state : Definition73AllEdgeRealAssociatedVariables d target.incidence)
    (edge : source.incidence.Edge) :
    (contactExpansion deletion presentations epsilon state).1 edge =
      state.1 (deletion.edgeMap edge) := rfl

theorem contactExpansion_retainedClock (deletion : ODeletion source target)
    (presentations : source.incidence.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) (state : Definition73AllEdgeRealAssociatedVariables d target.incidence)
    (atom : source.incidence.Atom) (hretained : atom ≠ deletion.site.atom) :
    (contactExpansion deletion presentations epsilon state).2 atom =
      state.2 (deletion.atomEquiv ⟨atom, hretained⟩) := by
  simp only [contactExpansion, Function.update_of_ne hretained, zeroExpansion,
    dite_eq_right hretained]

private theorem stateTransport_update_site (deletion : ODeletion source target)
    (state : Definition73AllEdgeRealAssociatedVariables d source.incidence) (time : ℝ) :
    deletion.definition73RealAssociatedStateTransport
        (state.1, Function.update state.2 deletion.site.atom time) =
      deletion.definition73RealAssociatedStateTransport state := by
  unfold ODeletion.definition73RealAssociatedStateTransport
  refine Prod.ext rfl ?_
  funext atom
  show Function.update state.2 deletion.site.atom time (deletion.atomEquiv.symm atom).1 =
    state.2 (deletion.atomEquiv.symm atom).1
  exact Function.update_of_ne (deletion.atomEquiv.symm atom).2 _ _

/-- The reconstruction reads back to the SAME complete target everywhere. -/
theorem stateTransport_contactExpansion (deletion : ODeletion source target)
    (presentations : source.incidence.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) (state : Definition73AllEdgeRealAssociatedVariables d target.incidence) :
    deletion.definition73RealAssociatedStateTransport
      (contactExpansion deletion presentations epsilon state) = state := by
  unfold contactExpansion
  rw [stateTransport_update_site, stateTransport_zeroExpansion]

/-- Exact one-step restoration of the same original Q, including any event
depending on the deleted clock: only an actual contact indicator remains. -/
theorem restoredObservable_step_eq_contact_indicator
    (deletion : ODeletion source target)
    (schedule : source.incidence.Definition73AtomLinearization)
    (presentations : source.incidence.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ)
    (Q : Definition73AllEdgeRealAssociatedVariables d source.incidence → ℝ≥0∞)
    (hQ : Measurable Q) :
    restoredObservable (.step deletion (.done target deletion.targetWellFormed))
        schedule presentations epsilon Q =
      (deletionContactSupport deletion presentations epsilon).indicator
        (fun state => Q (contactExpansion deletion presentations epsilon state)) := by
  funext state
  let chart : Definition73AllEdgeRealAssociatedVariables d source.incidence ≃ᵐ
      Definition73GrowingHistoryPrefix d source.incidence source.incidence.atomCount :=
    (definition73AtomOutputHistoryMeasurableEquiv
      deletion.sourceWellFormed.linePathWellFormed presentations).trans
      schedule.definition73GrowingHistoryTerminalMeasurableEquiv
  change clockBlockObservable schedule deletion.sourceWellFormed.linePathWellFormed presentations
      {schedule.indexOf deletion.site.atom} epsilon source.incidence.atomCount le_rfl
      (fun history => Q (chart.symm history)) (chart (zeroExpansion deletion state)) = _
  rw [clockBlockObservable_singleton_state schedule deletion.sourceWellFormed.linePathWellFormed
    presentations deletion.site.atom epsilon (zeroExpansion deletion state) Q hQ,
    lintegral_overlapClockKernel_eq_contact_indicator]
  rfl

/-- Dropping only the contact indicator gives the paper's literal same-Q
upper bound under the measurable incoming-contact reconstruction. -/
theorem restoredObservable_step_le_contactExpansion
    (deletion : ODeletion source target)
    (schedule : source.incidence.Definition73AtomLinearization)
    (presentations : source.incidence.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ)
    (Q : Definition73AllEdgeRealAssociatedVariables d source.incidence → ℝ≥0∞)
    (hQ : Measurable Q)
    (state : Definition73AllEdgeRealAssociatedVariables d target.incidence) :
    restoredObservable (.step deletion (.done target deletion.targetWellFormed))
        schedule presentations epsilon Q state ≤
      Q (contactExpansion deletion presentations epsilon state) := by
  rw [restoredObservable_step_eq_contact_indicator deletion schedule presentations epsilon Q hQ]
  exact Set.indicator_le_self _ _ state

/-- On the original regular-contact support, the deterministic contact
reconstruction returns every original coordinate, including the removed time. -/
theorem contactExpansion_stateTransport_of_regular
    (deletion : ODeletion source target)
    (presentations : source.incidence.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d source.incidence)
    (hregular : ∀ atom,
      state ∈ (presentations atom).definition73RegularContactStateSet epsilon) :
    contactExpansion deletion presentations epsilon
      (deletion.definition73RealAssociatedStateTransport state) = state := by
  have phases :
      (zeroExpansion deletion (deletion.definition73RealAssociatedStateTransport state)).1 =
        state.1 := by
    funext edge
    exact deletion.upperRepresentativePhaseTransport_apply_edgeMap_of_regular
      presentations epsilon state hregular edge
  have clock : incomingContactTime d
      (epsilon, deletedIncoming deletion presentations
        (deletion.definition73RealAssociatedStateTransport state)) =
      state.2 deletion.site.atom := by
    unfold deletedIncoming
    rw [phases]
    exact incomingContactTime_of_contact
      ((presentations deletion.site.atom).incomingPhasePair state.1)
      (hregular deletion.site.atom).1 (hregular deletion.site.atom).2.1
  apply Prod.ext
  · exact phases
  · funext atom
    by_cases heq : atom = deletion.site.atom
    · subst atom
      change Function.update _ deletion.site.atom _ deletion.site.atom = _
      rw [Function.update_self]
      exact clock
    · rw [contactExpansion_retainedClock deletion presentations epsilon _ atom heq]
      exact deletion.definition73RealAtomTimesTransport_atomEquiv state.2 ⟨atom, heq⟩

/-- Restore a finite certified deletion prefix in reverse order. Each step
uses the actual incoming phases of its reconstructed intermediate molecule.
The canonical intermediate presentation choices are exactly the choices in
`restoredObservable`; the initial family is arbitrary. -/
def prefixContactExpansion :
    {source target : MoleculeData} → ODeletionPrefix source target →
      source.incidence.Definition73AtomBranchPresentationFamily → ℝ →
      Definition73AllEdgeRealAssociatedVariables d target.incidence →
      Definition73AllEdgeRealAssociatedVariables d source.incidence
  | _, _, .done _ _, _, _, state => state
  | _, _, .step first rest, presentations, epsilon, state =>
      contactExpansion first presentations epsilon
        (prefixContactExpansion rest
          first.targetWellFormed.definition73AtomBranchPresentationFamily epsilon state)

theorem measurable_prefixContactExpansion (trace : ODeletionPrefix source target)
    (presentations : source.incidence.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) :
    Measurable (prefixContactExpansion (d := d) trace presentations epsilon) := by
  revert presentations
  induction trace with
  | done _ _ => intro _; exact measurable_id
  | step first rest ih =>
      intro presentations
      exact (measurable_contactExpansion first presentations epsilon).comp
        (ih first.targetWellFormed.definition73AtomBranchPresentationFamily)

/-- Every original edge reads exactly its actual final deletion-edge image. -/
theorem prefixContactExpansion_phase (trace : ODeletionPrefix source target)
    (presentations : source.incidence.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) (state : Definition73AllEdgeRealAssociatedVariables d target.incidence)
    (edge : source.incidence.Edge) :
    (prefixContactExpansion trace presentations epsilon state).1 edge =
      state.1 (trace.edgeMap edge) := by
  revert presentations state edge
  induction trace with
  | done _ _ => intro _ _ _; rfl
  | step first rest ih =>
      intro presentations state edge
      change (contactExpansion first presentations epsilon
        (prefixContactExpansion rest
          first.targetWellFormed.definition73AtomBranchPresentationFamily epsilon state)).1
            edge = _
      rw [contactExpansion_phase]
      exact ih _ state (first.edgeMap edge)

/-- The composite reconstruction reads back to the complete final target
everywhere, including all retained clocks and all fixed or empty edges. -/
theorem stateTransport_prefixContactExpansion (trace : ODeletionPrefix source target)
    (presentations : source.incidence.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) (state : Definition73AllEdgeRealAssociatedVariables d target.incidence) :
    trace.stateTransport (prefixContactExpansion trace presentations epsilon state) = state := by
  revert presentations state
  induction trace with
  | done _ _ => intro _ _; rfl
  | step first rest ih =>
      intro presentations state
      change rest.stateTransport (first.definition73RealAssociatedStateTransport
        (contactExpansion first presentations epsilon
          (prefixContactExpansion rest
            first.targetWellFormed.definition73AtomBranchPresentationFamily epsilon state))) = _
      rw [stateTransport_contactExpansion]
      exact ih _ state

/-- The whole prefix preserves the SAME arbitrary original Q in its
upper bound. Each deleted-contact indicator alone is dropped by ≤ 1;
deleted-clock dependence is evaluated at the proved measurable actual
contact reconstruction and is never discarded. -/
theorem restoredObservable_le_prefixContactExpansion
    (trace : ODeletionPrefix source target)
    (schedule : source.incidence.Definition73AtomLinearization)
    (presentations : source.incidence.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ)
    (Q : Definition73AllEdgeRealAssociatedVariables d source.incidence → ℝ≥0∞)
    (hQ : Measurable Q)
    (state : Definition73AllEdgeRealAssociatedVariables d target.incidence) :
    restoredObservable trace schedule presentations epsilon Q state ≤
      Q (prefixContactExpansion trace presentations epsilon state) := by
  revert schedule presentations Q hQ state
  induction trace with
  | done _ _ => intro _ _ _ _ _; exact le_rfl
  | step first rest ih =>
      intro schedule presentations Q hQ state
      let middleSchedule := first.targetWellFormed.parentAcyclic.definition73AtomLinearization
      let middlePresentations := first.targetWellFormed.definition73AtomBranchPresentationFamily
      let firstQ := restoredObservable (.step first (.done _ first.targetWellFormed))
        schedule presentations epsilon Q
      have hfirstQ : Measurable firstQ :=
        measurable_restoredObservable (.step first (.done _ first.targetWellFormed))
          schedule presentations epsilon hQ
      change restoredObservable rest middleSchedule middlePresentations epsilon firstQ state ≤
        Q (contactExpansion first presentations epsilon
          (prefixContactExpansion rest middlePresentations epsilon state))
      exact (ih middleSchedule middlePresentations firstQ hfirstQ state).trans
        (restoredObservable_step_le_contactExpansion first schedule presentations epsilon Q hQ _)

/-- Convenient endpoint name for the literal same-observable prefix bound. -/
theorem restoredObservable_prefix_le
    (trace : ODeletionPrefix source target)
    (schedule : source.incidence.Definition73AtomLinearization)
    (presentations : source.incidence.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ)
    (Q : Definition73AllEdgeRealAssociatedVariables d source.incidence → ℝ≥0∞)
    (hQ : Measurable Q)
    (state : Definition73AllEdgeRealAssociatedVariables d target.incidence) :
    restoredObservable trace schedule presentations epsilon Q state ≤
      Q (prefixContactExpansion trace presentations epsilon state) :=
  restoredObservable_le_prefixContactExpansion trace schedule presentations epsilon Q hQ state

/-- Inverse on the original genuine regular-contact support, rather than a
global inverse assertion on unconstrained arbitrary original tuples. -/
theorem prefixContactExpansion_stateTransport_of_regular
    (trace : ODeletionPrefix source target)
    (presentations : source.incidence.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d source.incidence)
    (hregular : ∀ atom,
      state ∈ (presentations atom).definition73RegularContactStateSet epsilon) :
    prefixContactExpansion trace presentations epsilon (trace.stateTransport state) = state := by
  revert presentations state hregular
  induction trace with
  | done _ _ => intro _ _ _; rfl
  | step first rest ih =>
      intro presentations state hregular
      let middlePresentations := first.targetWellFormed.definition73AtomBranchPresentationFamily
      have hmiddle : ∀ atom, first.definition73RealAssociatedStateTransport state ∈
          (middlePresentations atom).definition73RegularContactStateSet epsilon :=
        first.all_mem_regularContactStateSet_upperRepresentativePhaseTransport
          presentations middlePresentations epsilon state hregular
      change contactExpansion first presentations epsilon
        (prefixContactExpansion rest middlePresentations epsilon
          (rest.stateTransport (first.definition73RealAssociatedStateTransport state))) = state
      rw [ih middlePresentations _ hmiddle]
      exact contactExpansion_stateTransport_of_regular first presentations epsilon state hregular

/-- The actual original joint integral is bounded by the final joint
integral of the same arbitrary original observable in reconstructed
coordinates. The equality step is the existing genuine clock-block theorem. -/
theorem lintegral_actualRegular_le_prefixContactExpansion
    (trace : ODeletionPrefix source target)
    (sourceSchedule : source.incidence.Definition73AtomLinearization)
    (targetSchedule : target.incidence.Definition73AtomLinearization)
    (sourcePresentations : source.incidence.Definition73AtomBranchPresentationFamily)
    (targetPresentations : target.incidence.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ)
    (Q : Definition73AllEdgeRealAssociatedVariables d source.incidence → ℝ≥0∞)
    (hQ : Measurable Q) :
    (∫⁻ state, Q state
      ∂sourceSchedule.definition73ScheduledRegularJointMeasure sourcePresentations epsilon) ≤
      ∫⁻ state, Q (prefixContactExpansion trace sourcePresentations epsilon state)
        ∂targetSchedule.definition73ScheduledRegularJointMeasure targetPresentations epsilon := by
  rw [lintegral_actualRegular_eq_restoredObservable trace sourceSchedule targetSchedule
    sourcePresentations targetPresentations epsilon hQ]
  exact lintegral_mono
    (restoredObservable_le_prefixContactExpansion trace sourceSchedule sourcePresentations epsilon
      Q hQ)

end

end Boltzmann.Molecule.ActualODeletionContactReconstruction
