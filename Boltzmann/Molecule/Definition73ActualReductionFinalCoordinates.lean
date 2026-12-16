module

public import Boltzmann.Molecule.AssociatedReductionTrajectoryRecovery
public import Boltzmann.Molecule.Definition73AssembledLocalDomain
public import Boltzmann.Molecule.Definition73PhysicalInitialActualReductionGenericity

/-!
# Actual final physical coordinates from original absolute top phases

Locked source: arXiv:2408.07818v3, Definitions 3.7--3.8 and 3.22,
Remark 3.24, Definition 7.3, Remark 7.4(1), Proposition 7.5 and
Remark 7.6, printed pages 27--28, 32--33 and 64--67. The virtual edge
phases are based at absolute time zero, whereas the actual reduction is
observed on its original closed LOCAL window of duration H.

The WHOLE original strict time domain, translated by the exact inverse
clock, puts every local event strictly before H. Hence H belongs to the
literal time cell of each original top end. Actual trajectory recovery
on the original window reads that edge phase there. This strict terminal
exclusion is derived: at a genuine terminal collision a left-continuous
trajectory would instead retain its incoming value. No terminal-collision
outgoing-value assertion is made.

The first theorem uses the actual reduction's induced line/particle
equivalence and no supplied labeling alignment, regularity or event-time
injectivity. The second obtains its domain hypothesis simultaneously for
every actual normalized reduction at ordinary almost every physical
initial configuration. Empty lines and all original end statuses remain.
The final clock is kept literally as H + realClockOrigin; no layer
simplification, off-window equality, prescribed-flow identification,
input-sign bridge or Proposition 7.5 indicator identity is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical Set MeasureTheory Boltzmann.HardSphere
open scoped NNReal

noncomputable section

namespace AssociatedTopologicalReduction

/-- Every original top phase reads the actual final physical phase when
the actual absolute times lie in the WHOLE original strict domain. -/
theorem finalPhase_eq_freeTransport_absoluteTop_of_mem_realAssociatedTimeDomain
    {d : ℕ} {data : MoleculeData} {epsilon : ℝ} {tau : PositiveLayerWidth}
    {gamma : RawTrajectory d data.incidence.lineCount}
    (r : AssociatedTopologicalReduction data epsilon gamma tau.1)
    (hD : r.absoluteClockAtomTimes ∈
      definition73RealAssociatedTimeDomain data.layers tau)
    (line : data.incidence.Line) :
    gamma (associatedTransportTime data tau.1) (r.lineParticleEquiv line) =
      Kinetic.freeTransport
        ((associatedTransportTime data tau.1 : ℝ) + r.realClockOrigin)
        (r.absoluteClockEdgePhase
          (r.moleculeWellFormed.lineEndWellFormed.topEndOf line).1) := by
  let horizon : ℝ≥0 := associatedTransportTime data tau.1
  let hpath := r.moleculeWellFormed.linePathWellFormed
  let top := r.moleculeWellFormed.lineEndWellFormed.topEndOf line
  have before (atom : data.incidence.Atom) :
      (r.events.eventTime atom : ℝ) < (horizon : ℝ) := by
    have bound := (definition73AllEdgeClockOrigin_symm_time_mem_localWindows
      data tau (r.absoluteClockEdgePhase, r.absoluteClockAtomTimes) hD atom).2.2
    change (r.events.eventTime atom : ℝ) + r.realClockOrigin -
      r.realClockOrigin < (horizon : ℝ) at bound
    simpa only [add_sub_cancel_right] using bound
  have cell : horizon ∈ definition73EdgeTimeCell
      (fun atom ↦ (r.events.eventTime atom : ℝ)) top.1 := by
    constructor
    · intro atom _
      exact before atom
    · intro atom incidence
      by_cases empty : data.incidence.edgeForm top.1 = .emptyEnd
      · exact False.elim
          (hpath.not_edgeAtAtomOnSide_of_emptyEnd empty atom .bottom incidence)
      · exact False.elim
          (hpath.not_edgeAtAtomOnSide_bottom_of_topEnd top.2 empty atom incidence)
  have order : ∀ parent child, data.incidence.Parent parent child →
      (r.events.eventTime child : ℝ) < (r.events.eventTime parent : ℝ) := by
    intro parent child relation
    exact NNReal.coe_lt_coe.mpr (r.parent_time_order relation)
  have window : horizon ∈ associatedReductionTimeWindow data tau.1 := by
    change 0 ≤ horizon ∧ horizon ≤ associatedTransportTime data tau.1
    exact ⟨bot_le, le_rfl⟩
  have recovered := congrFun
    (r.eqOn_definition73AssembledTrajectory_localClock window)
    (r.lineParticleEquiv line)
  have assembled := hpath.definition73AssembledTrajectory_of_mem_edgeTimeCell
    r.lineParticleEquiv r.localClockEdgePhase
    (fun atom ↦ (r.events.eventTime atom : ℝ)) order top.1 horizon cell
  have owner : data.incidence.lineOfEdge top.1 = line :=
    r.moleculeWellFormed.lineEndWellFormed.lineOfEdge_topEndOf line
  rw [owner] at assembled
  exact recovered.trans
    (assembled.trans (r.freeTransport_absoluteClockEdgePhase top.1 (horizon : ℝ)).symm)

end AssociatedTopologicalReduction

namespace RawIncidence.Definition73AtomLinearization

/-- The final top-phase reader holds uniformly for ALL actual normalized
reductions after choosing an ordinary generic physical initial state. -/
theorem ae_definition73PhysicalInitial_actualReduction_finalPhase_eq_absoluteTop
    {data : MoleculeData} {d : ℕ}
    (schedule : data.incidence.Definition73AtomLinearization)
    (hpath : data.incidence.LinePathWellFormed)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon) (tau : PositiveLayerWidth) :
    ∀ᵐ initial : Configuration d data.incidence.lineCount ∂volume,
      ∀ (gamma : RawTrajectory d data.incidence.lineCount)
        (r : AssociatedTopologicalReduction data epsilon gamma tau.1),
        gamma 0 = initial → ∀ line : data.incidence.Line,
          gamma (associatedTransportTime data tau.1) (r.lineParticleEquiv line) =
            Kinetic.freeTransport
              ((associatedTransportTime data tau.1 : ℝ) + r.realClockOrigin)
              (r.absoluteClockEdgePhase
                (r.moleculeWellFormed.lineEndWellFormed.topEndOf line).1) := by
  filter_upwards
    [schedule.ae_definition73PhysicalInitial_actualReduction_regularContact_domain_injective
      hpath presentations hd he tau] with initial good
  intro gamma r initialEq line
  exact r.finalPhase_eq_freeTransport_absoluteTop_of_mem_realAssociatedTimeDomain
    (good gamma r initialEq).2.1 line

end RawIncidence.Definition73AtomLinearization

end

end Boltzmann.Molecule
