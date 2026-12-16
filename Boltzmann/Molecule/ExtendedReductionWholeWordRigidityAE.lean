module

public import Boltzmann.HardSphere.ExtendedReductionWholeWordRigidity
public import Boltzmann.Molecule.PhysicalInitialClockContactExclusion
public import Boltzmann.Molecule.PhysicalOpenGapCollisionWordBranch
public import Boltzmann.Molecule.ExtendedReductionUniformSuccessorContactExclusion

/-!
# Uniform rigidity of every admitted physical open-gap collision word

Locked source: arXiv:2408.07818v3, Definitions 3.7--3.8 and 4.1,
Remark 4.2 and Appendix A, printed pages 27--28, 35 and 186--188.
Intersect three already proved physical initial full-volume properties:
no collision at zero, no initial chart radius contact at its OWN clock,
and no immediate strict contact on any actual successor. All pointwise
boundary hypotheses of the finite whole-word induction are thus derived
on ONE initial AE set, before all actual certificates and real queries.

For every actual normalized E-reduction and exact strict-past cutoff,
every admitted word has exactly that cutoff length and its output is the
SAME actual physical query chart. A physical-branch corollary constructs
chronology, presentations and the cutoff from the actual reduction,
derives the original atom-count length bound, and removes the query chart
using its genuine inverse. Its input is precisely the physical gated
branch source, not a new support or phase-alignment hypothesis.

This is rigidity conditional on an EXISTING actual reduction. It is not
existence of a reduction for arbitrary selected histories, a converse
E-realization of every gate-valid word, or uniqueness of ordered codes:
opposite orientations may still describe the same collision. No disjoint
partition, support measurability or full selected-flow integral law is
inferred. Incoming query events and both closed-window endpoints remain.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory Set
open scoped NNReal

noncomputable section

/-- One initial AE set derives all boundary exclusions and identifies the
exact word length and actual query output for every supplied strict-past
cut. There are no remaining contact-genericity or alignment hypotheses. -/
theorem ae_extendedReduction_openGapWord_length_and_physicalQuery
    (data : MoleculeData) {d : ℕ} (hd : 0 < d) {epsilon : ℝ}
    (he : 0 < epsilon) (tau : ℝ≥0) :
    ∀ᵐ initial : Configuration d data.incidence.lineCount ∂volume,
      ∀ (certificate : HardSphere.ExtendedDynamicsCertificate epsilon initial)
        (r : AssociatedTopologicalReduction data epsilon certificate.trajectory tau)
        (schedule : data.incidence.Definition73AtomLinearization)
        (_presentations : data.incidence.Definition73AtomBranchPresentationFamily)
        (_monotone : Monotone
          (fun index => (r.events.eventTime (schedule.atomAt index) : ℝ)))
        (query : ℝ≥0) (_queryIn : query ∈ associatedReductionTimeWindow data tau)
        (count : ℕ) (_hcount : count ≤ data.incidence.atomCount)
        (_cut : ∀ atom, (schedule.indexOf atom).val < count ↔
          (r.events.eventTime atom : ℝ) < (query : ℝ))
        (word : List {pair : data.incidence.Line × data.incidence.Line // pair.1 ≠ pair.2}),
        let phases := definition73PhysicalLineClockMeasurableEquiv
          r.lineParticleEquiv r.realClockOrigin initial
        definition73ActualCollisionWordOpenGapGate r.epsilon_pos word
          r.realClockOrigin ((query : ℝ) + r.realClockOrigin) phases →
          word.length = count ∧
            definition73ActualCollisionWordBranch r.epsilon_pos word phases =
              definition73PhysicalLineClockMeasurableEquiv
                r.lineParticleEquiv ((query : ℝ) + r.realClockOrigin)
                (certificate.trajectory query) := by
  filter_upwards [
    HardSphere.ae_allTrajectories_noInitialCollision
      (d := d) (N := data.incidence.lineCount) he,
    ae_definition73PhysicalLineClock_allLabels_allClocks_noContact
      (M := data.incidence) (d := d) he,
    ae_extendedReduction_allSuccessors_noImmediateStrictContact data hd he tau]
    with initial noInitial noInitialRadius noSuccessor
  intro certificate r schedule presentations monotone query queryIn count hcount cut word
  dsimp only
  intro admitted
  let actualInitial : Definition73LinePhaseConfiguration d data.incidence :=
    definition73PhysicalLineClockMeasurableEquiv
      r.lineParticleEquiv r.realClockOrigin (certificate.trajectory 0)
  have noLower : ∀ first second : data.incidence.Line, first ≠ second →
      ¬ (r.realClockOrigin ∈ definition73IncomingTimes
          ((actualInitial first).1 - (actualInitial second).1)
          ((actualInitial first).2 - (actualInitial second).2) ∧
        ‖(actualInitial first).1 - (actualInitial second).1 +
          r.realClockOrigin • ((actualInitial first).2 - (actualInitial second).2)‖ = epsilon) := by
    intro first second _different contact
    apply noInitialRadius r.lineParticleEquiv r.realClockOrigin first second
    simpa only [actualInitial, certificate.initial] using contact.2
  have complete := certificate.associatedReduction_openGapWord_length_and_output_of_boundaryExclusion
    r schedule presentations monotone
      (noInitial certificate.trajectory certificate.initial)
      query queryIn count hcount cut
      (noSuccessor certificate r schedule presentations monotone) word noLower
  simp only [certificate.initial] at complete
  obtain ⟨length, output⟩ := complete admitted
  exact ⟨length, output.trans
    (r.absoluteClock_physicalQuery_eq_scheduledFrontier
      schedule presentations count hcount query queryIn cut).symm⟩

/-- Every physical gated word through a generic initial point has the
SAME actual E-query output and at most the ORIGINAL atom count letters.
Chronology, cutoff, presentation family and inverse-clock output are
constructed from the actual reduction, never additional hypotheses. -/
theorem ae_extendedReduction_physicalOpenGapBranch_eq_query_and_length_le
    (data : MoleculeData) {d : ℕ} (hd : 0 < d) {epsilon : ℝ}
    (he : 0 < epsilon) (tau : ℝ≥0) :
    ∀ᵐ initial : Configuration d data.incidence.lineCount ∂volume,
      ∀ (certificate : HardSphere.ExtendedDynamicsCertificate epsilon initial)
        (r : AssociatedTopologicalReduction data epsilon certificate.trajectory tau)
        (query : ℝ≥0) (_queryIn : query ∈ associatedReductionTimeWindow data tau)
        (word : List {pair : data.incidence.Line × data.incidence.Line // pair.1 ≠ pair.2}),
        let branch := definition73PhysicalOpenGapCollisionWordBranch
          r.epsilon_pos r.lineParticleEquiv r.realClockOrigin
          ((query : ℝ) + r.realClockOrigin) word
        initial ∈ branch.source →
          word.length ≤ data.incidence.atomCount ∧
            branch initial = certificate.trajectory query := by
  filter_upwards [ae_extendedReduction_openGapWord_length_and_physicalQuery
    data hd he tau] with initial rigid
  intro certificate r query queryIn word
  dsimp only
  intro member
  let presentations := r.moleculeWellFormed.definition73AtomBranchPresentationFamily
  let times : Definition73RealAtomTimes data.incidence :=
    fun atom => (r.events.eventTime atom : ℝ)
  have order : ∀ parent child, data.incidence.Parent parent child →
      times child < times parent := by
    intro parent child relation
    exact NNReal.coe_lt_coe.mpr (r.parent_time_order relation)
  obtain ⟨schedule, monotone, count, bounded, cut⟩ :=
    RawIncidence.exists_definition73ChronologicalStrictPastPrefix times order (query : ℝ)
  have admitted : definition73ActualCollisionWordOpenGapGate r.epsilon_pos word
      r.realClockOrigin ((query : ℝ) + r.realClockOrigin)
      (definition73PhysicalLineClockMeasurableEquiv
        r.lineParticleEquiv r.realClockOrigin initial) := by
    simpa only [definition73PhysicalOpenGapCollisionWordBranch_source,
      Set.mem_preimage, Set.mem_ofPred_eq] using member
  obtain ⟨length, output⟩ := rigid certificate r schedule presentations monotone
    query queryIn count bounded cut word admitted
  refine ⟨length.trans_le bounded, ?_⟩
  change (definition73PhysicalLineClockMeasurableEquiv
      r.lineParticleEquiv ((query : ℝ) + r.realClockOrigin)).symm
      (definition73ActualCollisionWordBranch r.epsilon_pos word
        (definition73PhysicalLineClockMeasurableEquiv
          r.lineParticleEquiv r.realClockOrigin initial)) = _
  rw [output, MeasurableEquiv.symm_apply_apply]

end

end Boltzmann.Molecule
