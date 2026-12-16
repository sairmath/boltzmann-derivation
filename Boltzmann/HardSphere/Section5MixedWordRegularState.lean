module

public import Boltzmann.HardSphere.Section5MixedWordActualPhases
public import Boltzmann.Molecule.AssociatedReductionResidualContact

/-!
# Original regular state of the actual mixed chronological word

The actual original C-prefix phases and the unchanged absolute event clocks
are assigned to the literal mixed word. C events use the original actual
reduction's regular-contact and serial-output equations. O events use the
same actual ambient contact, its proved nongrazing sign, and the unchanged
original prefix state.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ChronologicalMixedWord
open Classical Boltzmann.Molecule
open scoped NNReal InnerProductSpace
noncomputable section

variable {d N ell : ℕ} (base : Definition55FullOneLayerCMolecule N ell)
  (G : Finset (Definition510PossibleOverlap base))
  {epsilon : ℝ} {tau : ℝ≥0} {gamma : RawTrajectory d base.1.data.incidence.lineCount}
  (reduction : AssociatedTopologicalReduction base.1.data epsilon gamma tau)
  (schedule : base.1.data.incidence.Definition73AtomLinearization)
  (times : (Fin base.1.data.incidence.atomCount ⊕ G) → ℝ≥0)
  (injective : Function.Injective times)

local notation "Word" => originalEventWord base G times injective schedule
local notation "Events" => originalWordEventEquiv base G times injective schedule
local notation "Kinds" => originalWordKinds base G times injective schedule
private def sourcePresentations (original : Definition55FullOneLayerCMolecule N ell) :
    original.1.data.incidence.Definition73AtomBranchPresentationFamily :=
  original.1.wellFormed.definition73AtomBranchPresentationFamily
local notation "Presentations" => sourcePresentations base
local notation "States" => originalFrontierState reduction schedule Presentations Events

/-- The SAME original absolute phases and clocks on the mixed-word carriers. -/
def originalWordAssociatedState : Definition73AllEdgeRealAssociatedVariables d (raw Word Kinds) :=
  (edgePhases Word States Kinds, fun atom =>
    (times (Events ((physicalCollisionWordAtomEquivIdentity Word).symm atom)) : ℝ) + reduction.realClockOrigin)

/-- Every mixed-word atom keeps its original physical four-port presentation. -/
def originalWordPresentations : (raw Word Kinds).Definition73AtomBranchPresentationFamily :=
  fun atom => (physicalCollisionWordAtomEquivIdentity Word).apply_symm_apply atom ▸
    presentation Word Kinds ((physicalCollisionWordAtomEquivIdentity Word).symm atom)

local notation "State" => originalWordAssociatedState base G reduction schedule times injective

variable (cOrdered : StrictMono (fun atom : Fin base.1.data.incidence.atomCount => times (Sum.inl atom)))
  (cTimes : ∀ atom : Fin base.1.data.incidence.atomCount,
    times (Sum.inl atom) = reduction.events.eventTime (schedule.atomAt atom))

include cOrdered cTimes in
private theorem original_C_regular (atom : Fin base.1.data.incidence.atomCount) :
    State ∈ (presentation Word Kinds ((Events).symm (Sum.inl atom))).definition73RegularContactStateSet epsilon := by
  let original := Presentations (schedule.atomAt atom)
  have incoming :
      (presentation Word Kinds ((Events).symm (Sum.inl atom))).incomingPhasePair (State).1 =
        original.incomingPhasePair reduction.absoluteClockEdgePhase := by
    erw [originalWord_incoming, Equiv.apply_symm_apply]
    change (States ((Events).symm (Sum.inl atom)).val
        (Identity.equivFin (base.1.data.incidence.lineOfEdge (base.1.data.incidence.portEdge original.bottomFirst))),
      States ((Events).symm (Sum.inl atom)).val
        (Identity.equivFin (base.1.data.incidence.lineOfEdge (base.1.data.incidence.portEdge original.bottomSecond)))) = _
    rw [originalFrontierState_C_incoming reduction schedule Presentations Events
        (originalWordEventEquiv_C_strictMono base G times injective schedule cOrdered) atom original.bottomFirst original.bottomFirst_mem,
      originalFrontierState_C_incoming reduction schedule Presentations Events
        (originalWordEventEquiv_C_strictMono base G times injective schedule cOrdered) atom original.bottomSecond original.bottomSecond_mem]
    rfl
  have outgoing :
      (presentation Word Kinds ((Events).symm (Sum.inl atom))).outgoingPhasePair (State).1 =
        original.outgoingPhasePair reduction.absoluteClockEdgePhase := by
    erw [originalWord_outgoing base G reduction schedule times injective cOrdered, Equiv.apply_symm_apply]
    exact originalFrontierState_C_outgoing reduction schedule Presentations Events
      (originalWordEventEquiv_C_strictMono base G times injective schedule cOrdered) atom
  have clock : (State).2 (physicalCollisionWordAtomEquivIdentity Word ((Events).symm (Sum.inl atom))) =
      reduction.absoluteClockAtomTimes (schedule.atomAt atom) := by
    simp only [originalWordAssociatedState, Equiv.symm_apply_apply, Equiv.apply_symm_apply, cTimes]
    rfl
  have kind : (raw Word Kinds).atomKind
      (physicalCollisionWordAtomEquivIdentity Word ((Events).symm (Sum.inl atom))) = .C := by
    simp only [raw, Equiv.symm_apply_apply, originalWordKinds, Equiv.apply_symm_apply, Sum.elim_inl]
  change _ ∧ _ ∧ _
  rw [incoming, outgoing, clock, kind]
  have serial := reduction.absoluteClockEdgePhase_topPair_eq_serialOutput original
  rw [base.1.isCMolecule] at serial
  exact ⟨reduction.absoluteClock_incomingTime_of_C original (base.1.isCMolecule _),
    (reduction.absoluteClock_separationNorm_and_incomingCoefficient original).1, serial⟩

private theorem strictContact_of_readers
    {dimension particles : ℕ} {radius : ℝ} (positive : 0 < radius)
    (state : Configuration dimension particles) (first second : Fin particles) (different : first ≠ second)
    (phases : PhasePoint dimension × PhasePoint dimension) (clock : ℝ)
    (firstRead : state first = Kinetic.freeTransport clock phases.1)
    (secondRead : state second = Kinetic.freeTransport clock phases.2)
    (contact : Precollisional radius (state first) (state second))
    (nongrazing : HasNoGrazingContact radius state) :
    clock ∈ definition73IncomingTimes (phases.1.1 - phases.2.1) (phases.1.2 - phases.2.2) ∧
      ‖phases.1.1 - phases.2.1 + clock • (phases.1.2 - phases.2.2)‖ = radius := by
  obtain ⟨normal, pre⟩ := contact
  have scalarNonzero := nongrazing ⟨different, contactAtNormal_dist positive.le pre.1⟩
  have coefficientNonzero :=
    (contactNormalVelocityScalar_eq_zero_iff_collisionCoefficient_eq_zero positive state first second normal pre.1).not.mp scalarNonzero
  have scalarNegative : contactNormalVelocityScalar state first second < 0 := by
    rw [contactNormalVelocityScalar_eq_mul_collisionCoefficient state first second normal pre.1]
    exact mul_neg_of_pos_of_neg positive (lt_of_le_of_ne pre.2 coefficientNonzero)
  have relative : phases.1.1 - phases.2.1 + clock • (phases.1.2 - phases.2.2) = radius • normal := by
    have equation := pre.1.1
    rw [firstRead, secondRead] at equation
    calc
      _ = (phases.1.1 + clock • phases.1.2) - (phases.2.1 + clock • phases.2.2) := by module
      _ = _ := equation
  constructor
  · rw [contactNormalVelocityScalar, firstRead, secondRead] at scalarNegative
    change ⟪phases.1.2 - phases.2.2,
      (phases.1.1 + clock • phases.1.2) - (phases.2.1 + clock • phases.2.2)⟫_ℝ < 0 at scalarNegative
    change ⟪phases.1.2 - phases.2.2, phases.1.1 - phases.2.1 + clock • (phases.1.2 - phases.2.2)⟫_ℝ < 0
    convert scalarNegative using 2
    module
  · rw [relative, norm_smul, pre.1.2, mul_one, Real.norm_eq_abs, abs_of_pos positive]

include cOrdered cTimes in
private theorem original_O_regular
    (named : reduction.lineParticleEquiv = Identity.equivFin) (overlap : G)
    (contact : Precollisional epsilon
      (gamma (times (Sum.inr overlap)) (Identity.equivFin (base.1.data.incidence.lineOfEdge overlap.1.firstEdge)))
      (gamma (times (Sum.inr overlap)) (Identity.equivFin (base.1.data.incidence.lineOfEdge overlap.1.secondEdge))))
    (nongrazing : HasNoGrazingContact epsilon (gamma (times (Sum.inr overlap))))
    (bounded : times (Sum.inr overlap) ≤ tau) :
    State ∈ (presentation Word Kinds ((Events).symm (Sum.inr overlap))).definition73RegularContactStateSet epsilon := by
  let event := (Events).symm (Sum.inr overlap)
  let pair := originalEventPair base G schedule (Sum.inr overlap)
  let phases := (States event.val pair.1.1, States event.val pair.1.2)
  have inWindow : times (Events event) ∈ associatedReductionTimeWindow base.1.data tau := by
    simpa only [event, Equiv.apply_symm_apply, associatedReductionTimeWindow, base.1.associatedTransportTime_eq] using
      (show times (Sum.inr overlap) ∈ Set.Icc 0 tau from ⟨zero_le, bounded⟩)
  have firstRead := originalWord_query base G reduction schedule times injective cOrdered named cTimes event inWindow pair.1.1
  have secondRead := originalWord_query base G reduction schedule times injective cOrdered named cTimes event inWindow pair.1.2
  simp only [event, Equiv.apply_symm_apply] at firstRead secondRead
  have geometric := strictContact_of_readers reduction.epsilon_pos
    (gamma (times (Sum.inr overlap))) pair.1.1 pair.1.2 pair.2 phases
    ((times (Sum.inr overlap) : ℝ) + reduction.realClockOrigin) firstRead secondRead contact nongrazing
  have incoming : (presentation Word Kinds event).incomingPhasePair (State).1 = phases := by
    erw [originalWord_incoming]
    simp only [event, Equiv.apply_symm_apply]
    rfl
  have outgoing : (presentation Word Kinds event).outgoingPhasePair (State).1 = phases := by
    erw [originalWord_outgoing base G reduction schedule times injective cOrdered]
    simp only [event, Equiv.apply_symm_apply]
    erw [originalFrontierState_after_O reduction schedule Presentations Events]
  have clock : (State).2 (physicalCollisionWordAtomEquivIdentity Word event) =
      (times (Sum.inr overlap) : ℝ) + reduction.realClockOrigin := by
    simp only [originalWordAssociatedState, Equiv.symm_apply_apply, event, Equiv.apply_symm_apply]
  have kind : (raw Word Kinds).atomKind (physicalCollisionWordAtomEquivIdentity Word event) = .O := by
    simp only [raw, Equiv.symm_apply_apply, originalWordKinds, event, Equiv.apply_symm_apply, Sum.elim_inr]
  change _ ∧ _ ∧ _
  rw [incoming, outgoing, clock, kind]
  exact ⟨geometric.1, geometric.2, rfl⟩

include cOrdered cTimes in
/-- The actual original C equations and the actual selected nongrazing O
contacts make EVERY atom of the literal constructed mixed word regular.
The complete shared-edge state is the one explicitly constructed above. -/
theorem originalWordAssociatedState_regular
    (named : reduction.lineParticleEquiv = Identity.equivFin)
    (contacts : ∀ overlap : G, Precollisional epsilon
      (gamma (times (Sum.inr overlap)) (Identity.equivFin (base.1.data.incidence.lineOfEdge overlap.1.firstEdge)))
      (gamma (times (Sum.inr overlap)) (Identity.equivFin (base.1.data.incidence.lineOfEdge overlap.1.secondEdge))))
    (nongrazing : ∀ overlap : G, HasNoGrazingContact epsilon (gamma (times (Sum.inr overlap))))
    (bounded : ∀ overlap : G, times (Sum.inr overlap) ≤ tau) :
    ∀ atom : (raw Word Kinds).Atom,
      State ∈ (originalWordPresentations base G schedule times injective atom).definition73RegularContactStateSet epsilon := by
  intro atom
  obtain ⟨event, rfl⟩ := (physicalCollisionWordAtomEquivIdentity Word).surjective atom
  change State ∈ (presentation Word Kinds event).definition73RegularContactStateSet epsilon
  obtain ⟨source, rfl⟩ := (Events).symm.surjective event
  cases source with
  | inl original => exact original_C_regular base G reduction schedule times injective cOrdered cTimes original
  | inr overlap =>
      exact original_O_regular base G reduction schedule times injective cOrdered cTimes
        named overlap (contacts overlap) (nongrazing overlap) (bounded overlap)

end
end Boltzmann.HardSphere.Section5ChronologicalMixedWord
