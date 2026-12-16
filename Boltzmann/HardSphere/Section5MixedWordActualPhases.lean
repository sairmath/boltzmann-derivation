module

public import Boltzmann.HardSphere.Section5MixedEventWord
public import Boltzmann.HardSphere.Section5MixedWordOriginalFrontier
public import Boltzmann.HardSphere.Section5MixedWordGapPhases

/-!
# Actual original phases on the merged C/O word

The original actual C frontier supplies the phase tuple at each merged
prefix. Its proved C update and O identity give locality on the exact
physical word. Consequently the literal gap assignment has both original
incoming and outgoing event readers without any phase-alignment premise.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ChronologicalMixedWord
open Classical Boltzmann.Molecule
open scoped NNReal
noncomputable section

variable {d N ell : ℕ} (base : Definition55FullOneLayerCMolecule N ell)
  (G : Finset (Definition510PossibleOverlap base))
  {epsilon : ℝ} {tau : ℝ≥0} {gamma : RawTrajectory d base.1.data.incidence.lineCount}
  (reduction : AssociatedTopologicalReduction base.1.data epsilon gamma tau)
  (schedule : base.1.data.incidence.Definition73AtomLinearization)
  (times : (Fin base.1.data.incidence.atomCount ⊕ G) → ℝ≥0)
  (injective : Function.Injective times)
  (cOrdered : StrictMono (fun atom : Fin base.1.data.incidence.atomCount => times (Sum.inl atom)))

local notation "Word" => originalEventWord base G times injective schedule
local notation "Events" => originalWordEventEquiv base G times injective schedule
local notation "Kinds" => originalWordKinds base G times injective schedule
private def sourcePresentations (original : Definition55FullOneLayerCMolecule N ell) :
    original.1.data.incidence.Definition73AtomBranchPresentationFamily :=
  original.1.wellFormed.definition73AtomBranchPresentationFamily
local notation "Presentations" => sourcePresentations base
local notation "States" => originalFrontierState reduction schedule Presentations Events

include cOrdered in
/-- The constructed actual chronological prefix states change only the
two SAME physical participants recorded at each original word position. -/
theorem originalWord_states_locality :
    ∀ (event : Fin (Word).length) particle,
      event ∉ physicalCollisionWordTouches Word particle →
        States (event.val + 1) particle = States event.val particle := by
  intro event particle absent
  obtain ⟨source, rfl⟩ := (Events).symm.surjective event
  cases source with
  | inl atom =>
      have notParticipants :
          (originalEventPair base G schedule (Sum.inl atom)).1.1 ≠ particle ∧
          (originalEventPair base G schedule (Sum.inl atom)).1.2 ≠ particle := by
        simpa only [physicalCollisionWordTouches, Finset.mem_filter, Finset.mem_univ, true_and,
          physicalCollisionWordParticipant, originalEventWord_get, Equiv.apply_symm_apply, not_or] using absent
      obtain ⟨line, rfl⟩ := (Identity.equivFin : base.1.data.incidence.Line ≃ _).surjective particle
      apply originalFrontierState_C_locality reduction schedule Presentations Events
        (originalWordEventEquiv_C_strictMono base G times injective schedule cOrdered) atom line
      · intro sameLine
        apply notParticipants.1
        exact congrArg Identity.equivFin sameLine.symm
      · intro sameLine
        apply notParticipants.2
        exact congrArg Identity.equivFin sameLine.symm
  | inr overlap =>
      exact congrFun (originalFrontierState_after_O reduction schedule Presentations Events overlap) particle

/-- Both original incoming phases on every actual mixed-word event. -/
theorem originalWord_incoming (event : Fin (Word).length) :
    (presentation Word Kinds event).incomingPhasePair (edgePhases Word States Kinds) =
      (States event.val (originalEventPair base G schedule (Events event)).1.1,
        States event.val (originalEventPair base G schedule (Events event)).1.2) := by
  rw [presentation_incoming, originalEventWord_get]

include cOrdered in
/-- Both original outgoing phases on every actual mixed-word event. -/
theorem originalWord_outgoing (event : Fin (Word).length) :
    (presentation Word Kinds event).outgoingPhasePair (edgePhases Word States Kinds) =
      (States (event.val + 1) (originalEventPair base G schedule (Events event)).1.1,
        States (event.val + 1) (originalEventPair base G schedule (Events event)).1.2) := by
  rw [presentation_outgoing Word States Kinds
    (originalWord_states_locality base G reduction schedule times injective cOrdered), originalEventWord_get]

include cOrdered in
/-- The constructed incoming prefix reads the actual closed history at
every merged event, including O events between the original C clocks. -/
theorem originalWord_query
    (named : reduction.lineParticleEquiv = Identity.equivFin)
    (cTimes : ∀ atom : Fin base.1.data.incidence.atomCount,
      times (Sum.inl atom) = reduction.events.eventTime (schedule.atomAt atom))
    (event : Fin (Word).length)
    (inWindow : times (Events event) ∈ associatedReductionTimeWindow base.1.data tau)
    (particle : Fin base.1.data.incidence.lineCount) :
    gamma (times (Events event)) particle =
      Kinetic.freeTransport ((times (Events event) : ℝ) + reduction.realClockOrigin)
        (States event.val particle) := by
  apply originalFrontierState_query reduction schedule Presentations Events
    (originalWordEventEquiv_C_strictMono base G times injective schedule cOrdered)
    named event.val (times (Events event)) inWindow
  intro atom
  have before := (originalWordEventEquiv_time_strictMono base G times injective schedule).lt_iff_lt
    (a := (Events).symm (Sum.inl (schedule.indexOf atom))) (b := event)
  simp only [Function.comp_apply, Equiv.apply_symm_apply, cTimes, schedule.atomAt_indexOf] at before
  exact before.symm.trans NNReal.coe_lt_coe.symm

end
end Boltzmann.HardSphere.Section5ChronologicalMixedWord
