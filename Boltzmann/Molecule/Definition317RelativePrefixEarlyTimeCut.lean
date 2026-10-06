module

public import Boltzmann.Molecule.Definition317RelativePrefixEarlyClockAE

/-!
# Literal strict-time cuts before the candidate's final clipped layer

Every original time cut at or below the START of the final clipped layer
reads exactly the same original ambient atom set from an arbitrary genuine
relative candidate and from the actual whole reduction. The equality is
deduced from eventwise early identity. It neither changes the candidate's
last window nor extends identity to its final or higher ambient layers.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Definition317RelativePrefixEarlyTimeCut
open Classical Boltzmann.HardSphere MeasureTheory
open Definition317RelativePrefixEarlyCoverage Definition317RelativePrefixEarlyIdentity
open Definition317RelativeActualPrefixEvents Definition317RelativePrefixLayerReadback
open scoped NNReal
noncomputable section

private theorem early_of_event_before
    {d : ℕ} {ambient : MoleculeData} {epsilon : ℝ} {tau cutoff : ℝ≥0} {last : ℕ}
    {gamma : RawTrajectory d ambient.incidence.lineCount}
    (whole : AssociatedTopologicalReduction ambient epsilon gamma tau)
    (cutoffBound : cutoff ≤ ((last - 1 : ℕ) : ℝ≥0) * tau)
    (atom : ambient.incidence.Atom) (before : whole.events.eventTime atom < cutoff) :
    (ambient.layers.atomLayer atom).1 - ambient.layers.bounds.ellLo + 1 < last := by
  by_contra denied
  have indexBound : last - 1 ≤ (ambient.layers.atomLayer atom).1 - ambient.layers.bounds.ellLo := by omega
  have bound : ((last - 1 : ℕ) : ℝ≥0) * tau ≤
      (((ambient.layers.atomLayer atom).1 - ambient.layers.bounds.ellLo : ℕ) : ℝ≥0) * tau :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast indexBound) zero_le
  have lower := bound.trans (whole.layer_time atom).1
  exact (not_lt_of_ge lower) (before.trans_le cutoffBound)

/-- At EVERY original time cut at or below the start of the final clipped
layer, the arbitrary candidate's strict-past retained ambient identities
are exactly the actual whole reduction's strict completed set. This is an
early time-cut equality, not equality at the candidate's terminal query. -/
theorem candidate_early_time_filter_eq_actual
    {d : ℕ} {ambient : MoleculeData} {epsilon : ℝ} {tau : PositiveLayerWidth} {query cutoff : ℝ≥0}
    {labels : NormalizedLineLabeling ambient.incidence}
    {gamma : RawTrajectory d ambient.incidence.lineCount}
    (admissible : AdmissibleTrajectory epsilon gamma)
    {candidate : CompletedPrescribedCMoleculeReductionCandidate epsilon
      (historyFreeContinuation (restrictTrajectory gamma query)) tau.1 query}
    {completed : AtomSubmolecule ambient}
    (relative : CompletedPrescribedCandidateSubmoleculeRealization labels candidate completed)
    (whole : AssociatedTopologicalReduction ambient epsilon gamma tau.1)
    (onlyC : ambient.IsCMolecule) (bounded : query ≤ associatedTransportTime ambient tau.1)
    (domain : whole.absoluteClockAtomTimes ∈ definition73RealAssociatedTimeDomain ambient.layers tau)
    (named : whole.lineParticleEquiv = labels)
    (cutoffBound : cutoff ≤ ((candidate.data.layers.bounds.ellHi - 1 : ℕ) : ℝ≥0) * tau.1) :
    (completed.attach.filter (fun atom =>
      candidate.reduction.events.eventTime (relative.submoleculeRealization.atomEquiv atom) < cutoff)).image
        Subtype.val = whole.completedBefore cutoff := by
  let events := atomEquivActualCompleted admissible relative whole onlyC bounded
  ext atom
  constructor
  · intro member
    obtain ⟨retained, selected, equal⟩ := Finset.mem_image.mp member
    subst atom
    have before := (Finset.mem_filter.mp selected).2
    have actualBefore : whole.events.eventTime (events retained).1 < cutoff := by
      rw [atomEquivActualCompleted_time admissible relative whole onlyC bounded retained]
      exact before
    have matchedEarly := early_of_event_before whole cutoffBound (events retained).1 actualBefore
    have sourceEarly :=
      (atomEquivActualCompleted_earlyLayer admissible relative whole onlyC bounded domain retained).1.mp matchedEarly
    have fixed := atomEquivActualCompleted_eq_self_of_early admissible relative whole onlyC bounded domain
      named retained sourceEarly
    rw [fixed] at actualBefore
    simpa only [AssociatedTopologicalReduction.completedBefore, Finset.mem_filter,
      Finset.mem_univ, true_and] using actualBefore
  · intro member
    have before : whole.events.eventTime atom < cutoff := by
      simpa only [AssociatedTopologicalReduction.completedBefore, Finset.mem_filter,
        Finset.mem_univ, true_and] using member
    have early := early_of_event_before whole cutoffBound atom before
    have retained := all_early_layers_mem admissible relative whole onlyC bounded domain atom early
    have fixed := atomEquivActualCompleted_eq_self_of_early admissible relative whole onlyC bounded domain
      named ⟨atom, retained⟩ early
    have clock := atomEquivActualCompleted_time admissible relative whole onlyC bounded ⟨atom, retained⟩
    rw [fixed] at clock
    refine Finset.mem_image.mpr ⟨⟨atom, retained⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, ?_⟩, rfl⟩
    rw [← clock]
    exact before

/-- ONE original physical-input conull set gives the literal early-time
filter equality for ALL actual C-reductions, admissible paths, closed
terminal queries, arbitrary relative candidates and allowed cut times.
Only the actual reduction's own physical labels are used. -/
theorem ae_actualReduction_candidate_early_time_filter
    {d : ℕ} {ambient : MoleculeData} (wf : ambient.WellFormed) (onlyC : ambient.IsCMolecule)
    (hd : 0 < d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth) :
    ∀ᵐ initial : Configuration d ambient.incidence.lineCount ∂volume,
      ∀ (gamma : RawTrajectory d ambient.incidence.lineCount)
        (whole : AssociatedTopologicalReduction ambient epsilon gamma tau.1),
        gamma 0 = initial → AdmissibleTrajectory epsilon gamma →
          ∀ query : ℝ≥0, query ≤ associatedTransportTime ambient tau.1 →
            ∀ (candidate : CompletedPrescribedCMoleculeReductionCandidate epsilon
                (historyFreeContinuation (restrictTrajectory gamma query)) tau.1 query)
              (completed : AtomSubmolecule ambient)
              (relative : CompletedPrescribedCandidateSubmoleculeRealization whole.lineParticleEquiv candidate completed)
              (cutoff : ℝ≥0),
              cutoff ≤ ((candidate.data.layers.bounds.ellHi - 1 : ℕ) : ℝ≥0) * tau.1 →
                (completed.attach.filter (fun atom =>
                  candidate.reduction.events.eventTime (relative.submoleculeRealization.atomEquiv atom) < cutoff)).image
                    Subtype.val = whole.completedBefore cutoff := by
  filter_upwards [wf.parentAcyclic.definition73AtomLinearization.ae_definition73PhysicalInitial_actualReduction_regularContact_domain_injective
    wf.linePathWellFormed wf.definition73AtomBranchPresentationFamily hd positive tau] with initial generic
  intro gamma whole initialized admissible query bounded candidate completed relative cutoff cutoffBound
  exact candidate_early_time_filter_eq_actual admissible relative whole onlyC bounded
    (generic gamma whole initialized).2.1 rfl cutoffBound

end
end Boltzmann.Molecule.Definition317RelativePrefixEarlyTimeCut
