module

public import Boltzmann.Molecule.ActualDeletionContactReconstruction
public import Boltzmann.Molecule.ActualODeletionPrefixReaders
public import Boltzmann.Molecule.Definition73ODeletionRetainedRegularity
public import Boltzmann.Molecule.Definition73LocalSwapCovariance

/-!
# The actual deletion clock restoration read on original states

Locked arXiv:2408.07818v3, Definition 3.10, Proposition 8.13 (printed
pp. 28, 72) and Definition 7.3(2) (p. 64).

The word-level pairing of (9.66) reads its output target state back as an
ORIGINAL source state through the actual clock restoration of the word's
deletion prefix (`restoredObservable`). This file records what that
restoration does at EVERY target state:

* it is the contact indicator of the deterministic reconstruction
  `prefixContactExpansion` (`restoredObservable_eq_indicator`), so it only
  evaluates the test at original states transported to the given target state
  (`restoredObservable_congr_fiber`) and is jointly measurable in an external
  parameter (`measurable_restoredObservable_parameter`);
* the transport of a regular original state keeps every retained atom's
  clock (`stateTransport_clock`), regular contact for any target presentations
  (`regular_stateTransport`) and its incoming cross section
  (`incomingFlux_stateTransport`).

No almost-everywhere statement, measure identity or estimate is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MixedFixedRootComposition.Reorder

open Classical MeasureTheory
open ActualODeletionPrefixClockBlock ActualODeletionContactReconstruction
open RawIncidence.Definition73AtomBranchPresentation
open scoped ENNReal

noncomputable section

variable {d : ℕ}

/-! ## The restoration as a contact indicator -/

/-- The contact support of the actual restoration of a deletion prefix. -/
def prefixContactSupport : {source target : MoleculeData} → ODeletionPrefix source target →
    source.incidence.Definition73AtomBranchPresentationFamily → ℝ →
    Set (Definition73AllEdgeRealAssociatedVariables d target.incidence)
  | _, _, .done _ _, _, _ => Set.univ
  | _, _, .step first rest, presentations, epsilon =>
      prefixContactSupport rest first.targetWellFormed.definition73AtomBranchPresentationFamily
          epsilon ∩
        prefixContactExpansion rest first.targetWellFormed.definition73AtomBranchPresentationFamily
          epsilon ⁻¹' deletionContactSupport first presentations epsilon

theorem measurableSet_prefixContactSupport {source target : MoleculeData}
    (trace : ODeletionPrefix source target) :
    ∀ (presentations : source.incidence.Definition73AtomBranchPresentationFamily)
      (epsilon : ℝ),
      MeasurableSet (prefixContactSupport (d := d) trace presentations epsilon) := by
  induction trace with
  | done _ _ => intro _ _; exact MeasurableSet.univ
  | step first rest ih =>
      intro presentations epsilon
      exact (ih _ epsilon).inter ((measurableSet_deletionContactSupport first presentations
        epsilon).preimage (measurable_prefixContactExpansion rest _ epsilon))

/-- **The actual restoration is the contact indicator of the deterministic
reconstruction**, at every target state. -/
theorem restoredObservable_eq_indicator {source target : MoleculeData}
    (trace : ODeletionPrefix source target) :
    ∀ (schedule : source.incidence.Definition73AtomLinearization)
      (presentations : source.incidence.Definition73AtomBranchPresentationFamily)
      (epsilon : ℝ)
      (Q : Definition73AllEdgeRealAssociatedVariables d source.incidence → ℝ≥0∞),
      Measurable Q →
      restoredObservable trace schedule presentations epsilon Q =
        (prefixContactSupport trace presentations epsilon).indicator
          (fun state => Q (prefixContactExpansion trace presentations epsilon state)) := by
  induction trace with
  | done _ _ =>
      intro schedule presentations epsilon Q hQ
      funext state
      simp only [prefixContactSupport, Set.indicator_univ]
      rfl
  | step first rest ih =>
      intro schedule presentations epsilon Q hQ
      let middleSchedule := first.targetWellFormed.parentAcyclic.definition73AtomLinearization
      let middlePresentations := first.targetWellFormed.definition73AtomBranchPresentationFamily
      have hOne : Measurable (restoredObservable (.step first (.done _ first.targetWellFormed))
          schedule presentations epsilon Q) :=
        measurable_restoredObservable _ schedule presentations epsilon hQ
      change restoredObservable rest middleSchedule middlePresentations epsilon
          (restoredObservable (.step first (.done _ first.targetWellFormed)) schedule
            presentations epsilon Q) = _
      rw [ih middleSchedule middlePresentations epsilon _ hOne,
        restoredObservable_step_eq_contact_indicator first schedule presentations epsilon Q hQ]
      funext state
      by_cases inner : state ∈ prefixContactSupport rest middlePresentations epsilon
      · by_cases outer : prefixContactExpansion rest middlePresentations epsilon state ∈
            deletionContactSupport first presentations epsilon
        · have both : state ∈ prefixContactSupport (.step first rest) presentations epsilon :=
            ⟨inner, outer⟩
          rw [Set.indicator_of_mem inner, Set.indicator_of_mem outer, Set.indicator_of_mem both]
          rfl
        · have notBoth : state ∉ prefixContactSupport (.step first rest) presentations epsilon :=
            fun both => outer both.2
          rw [Set.indicator_of_mem inner, Set.indicator_of_notMem outer,
            Set.indicator_of_notMem notBoth]
      · have notBoth : state ∉ prefixContactSupport (.step first rest) presentations epsilon :=
          fun both => inner both.1
        rw [Set.indicator_of_notMem inner, Set.indicator_of_notMem notBoth]

/-- The restoration evaluates the test only at original states transported
to the given target state. -/
theorem restoredObservable_congr_fiber {source target : MoleculeData}
    (trace : ODeletionPrefix source target)
    (schedule : source.incidence.Definition73AtomLinearization)
    (presentations : source.incidence.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ)
    {Q R : Definition73AllEdgeRealAssociatedVariables d source.incidence → ℝ≥0∞}
    (hQ : Measurable Q) (hR : Measurable R)
    (state : Definition73AllEdgeRealAssociatedVariables d target.incidence)
    (same : ∀ original, trace.stateTransport original = state → Q original = R original) :
    restoredObservable trace schedule presentations epsilon Q state =
      restoredObservable trace schedule presentations epsilon R state := by
  rw [restoredObservable_eq_indicator trace schedule presentations epsilon Q hQ,
    restoredObservable_eq_indicator trace schedule presentations epsilon R hR]
  by_cases member : state ∈ prefixContactSupport trace presentations epsilon
  · rw [Set.indicator_of_mem member, Set.indicator_of_mem member]
    exact same _ (stateTransport_prefixContactExpansion trace presentations epsilon state)
  · rw [Set.indicator_of_notMem member, Set.indicator_of_notMem member]

/-- Joint measurability of the restoration in an external parameter and the
target state. -/
theorem measurable_restoredObservable_parameter {source target : MoleculeData}
    (trace : ODeletionPrefix source target)
    (schedule : source.incidence.Definition73AtomLinearization)
    (presentations : source.incidence.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) {Theta : Type*} [MeasurableSpace Theta]
    {H : Theta × Definition73AllEdgeRealAssociatedVariables d source.incidence → ℝ≥0∞}
    (hH : Measurable H) :
    Measurable (fun input : Theta × Definition73AllEdgeRealAssociatedVariables d
        target.incidence =>
      restoredObservable trace schedule presentations epsilon (fun original => H (input.1, original))
        input.2) := by
  have formula : (fun input : Theta × Definition73AllEdgeRealAssociatedVariables d
        target.incidence =>
      restoredObservable trace schedule presentations epsilon (fun original => H (input.1, original))
        input.2) =
      fun input => if input.2 ∈ prefixContactSupport trace presentations epsilon then
        H (input.1, prefixContactExpansion trace presentations epsilon input.2) else 0 := by
    funext input
    rw [restoredObservable_eq_indicator trace schedule presentations epsilon
      (fun original => H (input.1, original)) (hH.comp (measurable_const.prodMk measurable_id))]
    rfl
  rw [formula]
  exact Measurable.ite ((measurableSet_prefixContactSupport trace presentations epsilon).preimage
      measurable_snd)
    (hH.comp (measurable_fst.prodMk
      ((measurable_prefixContactExpansion trace presentations epsilon).comp measurable_snd)))
    measurable_const

/-! ## Retained clocks, regular contact and incoming cross sections -/

/-- Every retained atom keeps its original clock. -/
theorem stateTransport_clock {source target : MoleculeData}
    (trace : ODeletionPrefix source target) :
    ∀ (state : Definition73AllEdgeRealAssociatedVariables d source.incidence)
      (atom : target.incidence.Atom),
      (trace.stateTransport state).2 atom = state.2 (trace.retainedAtomEmbedding atom) := by
  induction trace with
  | done _ _ => intro _ _; rfl
  | step first rest ih =>
      intro state atom
      exact ih (first.definition73RealAssociatedStateTransport state) atom

/-- Regular contact of every original atom transports to every target atom,
for any target presentations. -/
theorem regular_stateTransport {source target : MoleculeData}
    (trace : ODeletionPrefix source target) :
    ∀ (sourcePresentations : source.incidence.Definition73AtomBranchPresentationFamily)
      (targetPresentations : target.incidence.Definition73AtomBranchPresentationFamily)
      (epsilon : ℝ) (state : Definition73AllEdgeRealAssociatedVariables d source.incidence),
      (∀ atom, state ∈ (sourcePresentations atom).definition73RegularContactStateSet epsilon) →
      ∀ atom, trace.stateTransport state ∈
        (targetPresentations atom).definition73RegularContactStateSet epsilon := by
  induction trace with
  | done data wellFormed =>
      intro sourcePresentations targetPresentations epsilon state regular atom
      rw [← definition73RegularContactStateSet_eq_of_presentation wellFormed.linePathWellFormed
        (sourcePresentations atom) (targetPresentations atom) epsilon]
      exact regular atom
  | step first rest ih =>
      intro sourcePresentations targetPresentations epsilon state regular
      exact ih first.targetWellFormed.definition73AtomBranchPresentationFamily
        targetPresentations epsilon (first.definition73RealAssociatedStateTransport state)
        (first.all_mem_regularContactStateSet_upperRepresentativePhaseTransport
          sourcePresentations _ epsilon state regular)

private theorem incomingFlux_eq_of_presentation {M : RawIncidence}
    (hpath : M.LinePathWellFormed) {atom : M.Atom}
    (first second : M.Definition73AtomBranchPresentation atom) (epsilon : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d M) :
    definition73IncomingFlux epsilon (state.2 atom, first.incomingPhasePair state.1) =
      definition73IncomingFlux epsilon (state.2 atom, second.incomingPhasePair state.1) := by
  rcases direct_or_simultaneouslySwapped hpath first second with direct | swapped
  · rw [incomingPhasePair_eq_of_direct direct state.1]
  · rw [incomingPhasePair_eq_swap_of_simultaneouslySwapped swapped state.1]
    exact definition73IncomingFlux_branchSwap epsilon (state.2 atom, second.incomingPhasePair state.1)

private theorem incomingFlux_one_step {source target : MoleculeData}
    (deletion : ODeletion source target)
    (sourcePresentations : source.incidence.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) (state : Definition73AllEdgeRealAssociatedVariables d source.incidence)
    (hregular : ∀ atom,
      state ∈ (sourcePresentations atom).definition73RegularContactStateSet epsilon)
    (atom : target.incidence.Atom)
    (presentation : target.incidence.Definition73AtomBranchPresentation atom) :
    definition73IncomingFlux epsilon
        ((deletion.definition73RealAssociatedStateTransport state).2 atom,
          presentation.incomingPhasePair (deletion.definition73RealAssociatedStateTransport state).1) =
      definition73IncomingFlux epsilon (state.2 (deletion.atomEquiv.symm atom).1,
        (sourcePresentations (deletion.atomEquiv.symm atom).1).incomingPhasePair state.1) := by
  have portReader (port : target.incidence.Port) :
      deletion.upperRepresentativePhaseTransport state.1 (target.incidence.portEdge port) =
        state.1 (source.incidence.portEdge (deletion.portEquiv.symm port).1) := by
    have edgeMap := deletion.portEdge_map (deletion.portEquiv.symm port)
    simp only [Equiv.apply_symm_apply] at edgeMap
    rw [edgeMap]
    exact deletion.upperRepresentativePhaseTransport_apply_edgeMap_of_regular
      sourcePresentations epsilon state hregular _
  let pullback := deletion.pullbackDefinition73AtomBranchPresentation presentation
  have incoming :
      presentation.incomingPhasePair (deletion.upperRepresentativePhaseTransport state.1) =
        pullback.incomingPhasePair state.1 :=
    Prod.ext (portReader presentation.bottomFirst) (portReader presentation.bottomSecond)
  change definition73IncomingFlux epsilon (state.2 (deletion.atomEquiv.symm atom).1,
      presentation.incomingPhasePair (deletion.upperRepresentativePhaseTransport state.1)) = _
  rw [incoming]
  exact incomingFlux_eq_of_presentation deletion.sourceWellFormed.linePathWellFormed pullback
    (sourcePresentations (deletion.atomEquiv.symm atom).1) epsilon state

/-- **The incoming cross section of every retained atom is read on the
original state**, for any target and original presentations. -/
theorem incomingFlux_stateTransport {source target : MoleculeData}
    (trace : ODeletionPrefix source target) :
    ∀ (sourcePresentations : source.incidence.Definition73AtomBranchPresentationFamily)
      (targetPresentations : target.incidence.Definition73AtomBranchPresentationFamily)
      (epsilon : ℝ) (state : Definition73AllEdgeRealAssociatedVariables d source.incidence),
      (∀ atom, state ∈ (sourcePresentations atom).definition73RegularContactStateSet epsilon) →
      ∀ atom : target.incidence.Atom,
        definition73IncomingFlux epsilon ((trace.stateTransport state).2 atom,
            (targetPresentations atom).incomingPhasePair (trace.stateTransport state).1) =
          definition73IncomingFlux epsilon (state.2 (trace.retainedAtomEmbedding atom),
            (sourcePresentations (trace.retainedAtomEmbedding atom)).incomingPhasePair state.1) := by
  induction trace with
  | done data wellFormed =>
      intro sourcePresentations targetPresentations epsilon state _ atom
      exact incomingFlux_eq_of_presentation wellFormed.linePathWellFormed _ _ epsilon state
  | step first rest ih =>
      intro sourcePresentations targetPresentations epsilon state regular atom
      let middlePresentations := first.targetWellFormed.definition73AtomBranchPresentationFamily
      have middleRegular := first.all_mem_regularContactStateSet_upperRepresentativePhaseTransport
        sourcePresentations middlePresentations epsilon state regular
      exact (ih middlePresentations targetPresentations epsilon
          (first.definition73RealAssociatedStateTransport state) middleRegular atom).trans
        (incomingFlux_one_step first sourcePresentations epsilon state regular
          (rest.retainedAtomEmbedding atom) (middlePresentations _))

end

end Boltzmann.Molecule.MixedFixedRootComposition.Reorder
