import Boltzmann.Molecule.Definition317RelativeAnchoredLinePrefix
import Boltzmann.Molecule.AssociatedReductionInitialLineFlight

/-!
# Initial flight on every line of an omitted actual-past atom

An earlier original atom on such a line would anchor the candidate's
whole-query retained set to the actual strict past, contradicting the
omission. Thus EVERY original atom on the line is in or after the literal
candidate final layer. The actual layer-time bounds and original bottom
edge reader give free initial flight through the START of that final layer.

The cut is not the terminal query or the current source-piece boundary.
The candidate's original final/final+1 alternatives and overlapping closed
terminal bands are unchanged. No geometric candidate transfer is asserted.
-/

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Definition317ResidualInitialFlight
open Classical Boltzmann.HardSphere MeasureTheory
open Definition317RelativeAnchoredLinePrefix
open scoped NNReal
noncomputable section

variable {d : ℕ} {ambient : MoleculeData} {epsilon : ℝ} {tau : PositiveLayerWidth} {query : ℝ≥0}
variable {labels : NormalizedLineLabeling ambient.incidence}
variable {gamma : RawTrajectory d ambient.incidence.lineCount}
variable (admissible : AdmissibleTrajectory epsilon gamma)
variable {candidate : CompletedPrescribedCMoleculeReductionCandidate epsilon
  (historyFreeContinuation (restrictTrajectory gamma query)) tau.1 query}
variable {completed : AtomSubmolecule ambient}
variable (relative : CompletedPrescribedCandidateSubmoleculeRealization labels candidate completed)
variable (whole : AssociatedTopologicalReduction ambient epsilon gamma tau.1)
variable (onlyC : ambient.IsCMolecule) (bounded : query ≤ associatedTransportTime ambient tau.1)
variable (domain : whole.absoluteClockAtomTimes ∈ definition73RealAssociatedTimeDomain ambient.layers tau)
variable (named : whole.lineParticleEquiv = labels)

include admissible relative onlyC bounded domain named in
/-- Every original atom on a line containing an omitted actual-past atom
is at least in the candidate's literal final layer. An earlier anchor
would force equality of the whole-query sets on this same original line. -/
theorem omitted_past_line_localLayer_lower_bound
    {atom : ambient.incidence.Atom} (omitted : atom ∉ completed)
    (past : atom ∈ whole.completedBefore query)
    {line : ambient.incidence.Line} (onLine : ambient.incidence.AtomOnLine atom line)
    (other : ambient.incidence.Atom) (otherOn : ambient.incidence.AtomOnLine other line) :
    candidate.data.layers.bounds.ellHi ≤
      (ambient.layers.atomLayer other).1 - ambient.layers.bounds.ellLo + 1 := by
  by_contra denied
  have equal := retained_line_eq_actual_of_early_atom admissible relative whole onlyC bounded
    domain named line other otherOn (lt_of_not_ge denied)
  have member : atom ∈ completed ∩ ambient.incidence.atomsOnLine line := by
    rw [equal]
    exact Finset.mem_inter.mpr ⟨past, (ambient.incidence.mem_atomsOnLine _ _).mpr onLine⟩
  exact omitted (Finset.mem_inter.mp member).1

include admissible relative onlyC bounded domain named in
/-- Each such original physical particle freely transports its actual
initial phase through the START of the candidate's final layer, including
that endpoint. All other particles and all original events are retained. -/
theorem omitted_past_line_free_initial
    {atom : ambient.incidence.Atom} (omitted : atom ∉ completed)
    (past : atom ∈ whole.completedBefore query)
    {line : ambient.incidence.Line} (onLine : ambient.incidence.AtomOnLine atom line)
    (time : ℝ≥0)
    (early : time ≤ ((candidate.data.layers.bounds.ellHi - 1 : ℕ) : ℝ≥0) * tau.1) :
    gamma time (labels line) = Kinetic.freeTransport (time : ℝ) (gamma 0 (labels line)) := by
  have finalStartBefore : ((candidate.data.layers.bounds.ellHi - 1 : ℕ) : ℝ≥0) * tau.1 ≤ query := by
    rcases candidate.reduction.terminal_in_band with band | first
    · exact (mul_le_mul_of_nonneg_right
        (by exact_mod_cast Nat.sub_le candidate.data.layers.bounds.ellHi 1)
        (zero_le : (0 : ℝ≥0) ≤ tau.1)).trans band.1
    · rw [first.1]
      simp only [Nat.sub_self, Nat.cast_zero, zero_mul, zero_le]
  have noPrior (other : ambient.incidence.Atom)
      (otherOn : ambient.incidence.AtomOnLine other line) : time ≤ whole.events.eventTime other := by
    have lower := omitted_past_line_localLayer_lower_bound admissible relative whole onlyC bounded
      domain named omitted past onLine other otherOn
    have offset : candidate.data.layers.bounds.ellHi - 1 ≤
        (ambient.layers.atomLayer other).1 - ambient.layers.bounds.ellLo := by omega
    exact early.trans ((mul_le_mul_of_nonneg_right (by exact_mod_cast offset)
      (zero_le : (0 : ℝ≥0) ≤ tau.1)).trans (whole.layer_time other).1)
  have flight := whole.eq_freeTransport_initial_of_no_prior_line_atom line time
    (early.trans (finalStartBefore.trans bounded)) noPrior
  simpa only [named] using flight

/-- ONE original physical-input conull set gives the derived layer lower
bound and closed initial-flight reader for ALL actual named C-reductions,
genuine relative candidates, omitted actual-past atoms and incident lines.
No residual contact or supplied free-flight premise is required. -/
theorem ae_actualReduction_omitted_past_initial_flight
    {d : ℕ} {ambient : MoleculeData} (wf : ambient.WellFormed) (onlyC : ambient.IsCMolecule)
    (hd : 0 < d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth) :
    ∀ᵐ initial : Configuration d ambient.incidence.lineCount ∂volume,
      ∀ (gamma : RawTrajectory d ambient.incidence.lineCount)
        (whole : AssociatedTopologicalReduction ambient epsilon gamma tau.1),
        gamma 0 = initial → AdmissibleTrajectory epsilon gamma →
          ∀ query : ℝ≥0, query ≤ associatedTransportTime ambient tau.1 →
            ∀ (candidate : CompletedPrescribedCMoleculeReductionCandidate epsilon
                (historyFreeContinuation (restrictTrajectory gamma query)) tau.1 query)
              (completed : AtomSubmolecule ambient),
              CompletedPrescribedCandidateSubmoleculeRealization whole.lineParticleEquiv candidate completed →
              ∀ atom : ambient.incidence.Atom,
                atom ∉ completed → atom ∈ whole.completedBefore query →
                  ∀ line : ambient.incidence.Line, ambient.incidence.AtomOnLine atom line →
                    (∀ other : ambient.incidence.Atom, ambient.incidence.AtomOnLine other line →
                      candidate.data.layers.bounds.ellHi ≤
                        (ambient.layers.atomLayer other).1 - ambient.layers.bounds.ellLo + 1) ∧
                    (∀ time : ℝ≥0,
                      time ≤ ((candidate.data.layers.bounds.ellHi - 1 : ℕ) : ℝ≥0) * tau.1 →
                        gamma time (whole.lineParticleEquiv line) =
                          Kinetic.freeTransport (time : ℝ) (initial (whole.lineParticleEquiv line))) := by
  filter_upwards [wf.parentAcyclic.definition73AtomLinearization.ae_definition73PhysicalInitial_actualReduction_regularContact_domain_injective
    wf.linePathWellFormed wf.definition73AtomBranchPresentationFamily hd positive tau] with initial generic
  intro gamma whole initialized admissible query bounded candidate completed relative atom omitted past line onLine
  have domain := (generic gamma whole initialized).2.1
  refine ⟨fun other otherOn => omitted_past_line_localLayer_lower_bound admissible relative whole onlyC bounded
    domain rfl omitted past onLine other otherOn, ?_⟩
  intro time early
  simpa only [initialized] using omitted_past_line_free_initial admissible relative whole onlyC bounded
    domain rfl omitted past onLine time early

end
end Boltzmann.Molecule.Definition317ResidualInitialFlight
