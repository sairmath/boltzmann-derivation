module

public import Boltzmann.HardSphere.ClosedHistoryCollisionEventGraph
public import Boltzmann.HardSphere.ModifiedAEFixedQueryContactExclusion

/-!
# Physical collision-graph invariants of equal actual closed histories

Locked source: arXiv:2408.07818v3, Definitions 3.7--3.8, Remark 3.9,
Definition 3.17 with Footnote 6, Definition 4.3 and the complete proof of
Proposition 4.5 in Appendix A, printed pages 27--30, 35 and 186--188.

Two positive C-prefix views reducing extensions of the SAME closed
physical history have carrier-exact collision line graphs once both
terminal collisions are excluded. The graph comparison uses their actual
stored event equivalences and physical line labels, not equal cardinalities.
It preserves the literal collision time and fixes physical particles.

At each FIXED query, genuine backward-null preservation discharges BOTH
terminal exclusions simultaneously for ALL extensions of the actual
selected history. No measurability or oracle soundness is assumed for
this AE statement. Each supplied reduction and label agreement remains
an explicit conditional input; no such candidate is constructed here.

Only collision-graph connectedness and circuit rank are compared. The
Definition-3.13 bond recollision number is NOT identified with that rank.
There is no full molecule isomorphism, reconstruction, governing-rule
invariance, T-map measurability, or existence claim.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Combinatorics MeasureTheory
open scoped NNReal

noncomputable section

/-- Compare the actual collision line graphs through the literal closed
event graphs, retaining both endpoint exclusions explicitly. -/
def positivePrefixCollisionGraphIso_of_sameHistory
    {d N : ℕ} {epsilon : ℝ} {gamma delta : RawTrajectory d N}
    {tau terminal : ℝ≥0}
    (firstView secondView : Definition43PositiveCMoleculePrefixView N)
    (firstReduction : PrescribedTopologicalReduction firstView.data epsilon gamma tau terminal)
    (secondReduction : PrescribedTopologicalReduction secondView.data epsilon delta tau terminal)
    (firstLabels : Definition43PositiveParticleLabelAgreement firstView firstReduction)
    (secondLabels : Definition43PositiveParticleLabelAgreement secondView secondReduction)
    (history : TrajectoryPrefixEquivalent terminal gamma delta)
    (noFirst : ¬ CollisionAt epsilon gamma terminal)
    (noSecond : ¬ CollisionAt epsilon delta terminal) :
    FiniteUndirectedMultigraphIso
      (firstView.data.incidence.cCollisionLineGraph firstView.wellFormed.atomsHaveTwoBottomPorts)
      (secondView.data.incidence.cCollisionLineGraph secondView.wellFormed.atomsHaveTwoBottomPorts) := by
  letI := firstReduction.collisionEventFintype
  letI := secondReduction.collisionEventFintype
  exact (prescribedCollisionEventGraphIso firstView firstReduction firstLabels).trans
    ((history.closedCollisionEventGraphIso_of_not_terminalCollision epsilon
      noFirst noSecond firstReduction.collisionEventFintype secondReduction.collisionEventFintype).trans
      (prescribedCollisionEventGraphIso secondView secondReduction secondLabels).symm)

/-- The comparison fixes each physical particle, despite different line carriers. -/
theorem positivePrefixCollisionGraphIso_of_sameHistory_vertex
    {d N : ℕ} {epsilon : ℝ} {gamma delta : RawTrajectory d N}
    {tau terminal : ℝ≥0}
    (firstView secondView : Definition43PositiveCMoleculePrefixView N)
    (firstReduction : PrescribedTopologicalReduction firstView.data epsilon gamma tau terminal)
    (secondReduction : PrescribedTopologicalReduction secondView.data epsilon delta tau terminal)
    (firstLabels : Definition43PositiveParticleLabelAgreement firstView firstReduction)
    (secondLabels : Definition43PositiveParticleLabelAgreement secondView secondReduction)
    (history : TrajectoryPrefixEquivalent terminal gamma delta)
    (noFirst : ¬ CollisionAt epsilon gamma terminal)
    (noSecond : ¬ CollisionAt epsilon delta terminal)
    (line : firstView.data.incidence.Line) :
    (positivePrefixCollisionGraphIso_of_sameHistory
      firstView secondView firstReduction secondReduction firstLabels secondLabels
      history noFirst noSecond).vertexEquiv line =
      secondView.particleLabelEquiv.symm (firstView.particleLabelEquiv line) := rfl

/-- The exact collision-event correspondence preserves the stored event
time, not just event order or cardinality. -/
theorem positivePrefixCollisionGraphIso_of_sameHistory_eventTime
    {d N : ℕ} {epsilon : ℝ} {gamma delta : RawTrajectory d N}
    {tau terminal : ℝ≥0}
    (firstView secondView : Definition43PositiveCMoleculePrefixView N)
    (firstReduction : PrescribedTopologicalReduction firstView.data epsilon gamma tau terminal)
    (secondReduction : PrescribedTopologicalReduction secondView.data epsilon delta tau terminal)
    (firstLabels : Definition43PositiveParticleLabelAgreement firstView firstReduction)
    (secondLabels : Definition43PositiveParticleLabelAgreement secondView secondReduction)
    (history : TrajectoryPrefixEquivalent terminal gamma delta)
    (noFirst : ¬ CollisionAt epsilon gamma terminal)
    (noSecond : ¬ CollisionAt epsilon delta terminal)
    (atom : firstView.data.incidence.CollisionAtom) :
    secondReduction.events.eventTime
        ((positivePrefixCollisionGraphIso_of_sameHistory
      firstView secondView firstReduction secondReduction firstLabels secondLabels
      history noFirst noSecond).edgeEquiv atom).1 =
      firstReduction.events.eventTime atom.1 := by
  let comparison := positivePrefixCollisionGraphIso_of_sameHistory
      firstView secondView firstReduction secondReduction firstLabels secondLabels
      history noFirst noSecond
  have eventMap :
      secondReduction.events.collisionEquiv (comparison.edgeEquiv atom) =
        history.closedCollisionOccurrenceEquiv_of_not_terminalCollision epsilon
          noFirst noSecond (firstReduction.events.collisionEquiv atom) := by
    exact secondReduction.events.collisionEquiv.apply_symm_apply _
  calc
    secondReduction.events.eventTime (comparison.edgeEquiv atom).1 =
        (secondReduction.events.collisionEquiv (comparison.edgeEquiv atom)).time :=
      secondReduction.events.collision_time _
    _ = (firstReduction.events.collisionEquiv atom).time := by
      rw [eventMap]
      rfl
    _ = firstReduction.events.eventTime atom.1 :=
      (firstReduction.events.collision_time atom).symm

/-- Collision-graph connectedness of the SAME physical particles is
independent of the supplied positive reduction of the same closed history. -/
theorem positivePrefixCollisionGraphs_sameComponent_iff_of_sameHistory
    {d N : ℕ} {epsilon : ℝ} {gamma delta : RawTrajectory d N}
    {tau terminal : ℝ≥0}
    (firstView secondView : Definition43PositiveCMoleculePrefixView N)
    (firstReduction : PrescribedTopologicalReduction firstView.data epsilon gamma tau terminal)
    (secondReduction : PrescribedTopologicalReduction secondView.data epsilon delta tau terminal)
    (firstLabels : Definition43PositiveParticleLabelAgreement firstView firstReduction)
    (secondLabels : Definition43PositiveParticleLabelAgreement secondView secondReduction)
    (history : TrajectoryPrefixEquivalent terminal gamma delta)
    (noFirst : ¬ CollisionAt epsilon gamma terminal)
    (noSecond : ¬ CollisionAt epsilon delta terminal)
    (first second : Fin N) :
    (secondView.data.incidence.cCollisionLineGraph secondView.wellFormed.atomsHaveTwoBottomPorts).SameComponent
        (secondView.particleLabelEquiv.symm first)
          (secondView.particleLabelEquiv.symm second) ↔
      (firstView.data.incidence.cCollisionLineGraph firstView.wellFormed.atomsHaveTwoBottomPorts).SameComponent
        (firstView.particleLabelEquiv.symm first)
          (firstView.particleLabelEquiv.symm second) := by
  have comparison := (positivePrefixCollisionGraphIso_of_sameHistory
      firstView secondView firstReduction secondReduction firstLabels secondLabels
      history noFirst noSecond).sameComponent_iff
    (firstView.particleLabelEquiv.symm first) (firstView.particleLabelEquiv.symm second)
  simpa only [positivePrefixCollisionGraphIso_of_sameHistory_vertex,
    firstView.particleLabelEquiv.apply_symm_apply] using comparison

/-- Only the actual collision GRAPH rank is invariant here; this theorem
does not equate it with the Definition-3.13 bond recollision number. -/
theorem positivePrefixCollisionGraphs_circuitRank_eq_of_sameHistory
    {d N : ℕ} {epsilon : ℝ} {gamma delta : RawTrajectory d N}
    {tau terminal : ℝ≥0}
    (firstView secondView : Definition43PositiveCMoleculePrefixView N)
    (firstReduction : PrescribedTopologicalReduction firstView.data epsilon gamma tau terminal)
    (secondReduction : PrescribedTopologicalReduction secondView.data epsilon delta tau terminal)
    (firstLabels : Definition43PositiveParticleLabelAgreement firstView firstReduction)
    (secondLabels : Definition43PositiveParticleLabelAgreement secondView secondReduction)
    (history : TrajectoryPrefixEquivalent terminal gamma delta)
    (noFirst : ¬ CollisionAt epsilon gamma terminal)
    (noSecond : ¬ CollisionAt epsilon delta terminal) :
    (firstView.data.incidence.cCollisionLineGraph firstView.wellFormed.atomsHaveTwoBottomPorts).circuitRank =
      (secondView.data.incidence.cCollisionLineGraph secondView.wellFormed.atomsHaveTwoBottomPorts).circuitRank :=
  (positivePrefixCollisionGraphIso_of_sameHistory
      firstView secondView firstReduction secondReduction firstLabels secondLabels
      history noFirst noSecond).circuitRank_eq

namespace ModifiedDynamicsAERealization

/-- At a FIXED query, ONE initial AE set compares the collision connectedness
of ALL actual positive reductions of ALL extensions of the selected closed
history. Neither selected-map measurability nor a reduction oracle is needed. -/
theorem ae_allClosedHistoryPositiveReductions_sameComponent_iff_of_finiteCollisions
    {M : RawIncidence} {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    {Pro : ModifiedGoverningProperty d M.lineCount epsilon}
    (realization : ModifiedDynamicsAERealization epsilon Pro) (tau query : ℝ≥0)
    (finiteHistory : ∀ initial (outside : initial ∉ realization.exceptional),
      (collisionTimesUpTo epsilon (realization.certificate initial outside).trajectory query).Finite) :
    ∀ᵐ initial : Configuration d M.lineCount ∂volume,
      ∀ (gamma delta : RawTrajectory d M.lineCount),
        TrajectoryPrefixEquivalent query gamma (fun time => realization.flowMap time initial) →
        TrajectoryPrefixEquivalent query delta (fun time => realization.flowMap time initial) →
        ∀ (firstView secondView : Definition43PositiveCMoleculePrefixView M.lineCount)
          (firstReduction : PrescribedTopologicalReduction firstView.data epsilon gamma tau query)
          (secondReduction : PrescribedTopologicalReduction secondView.data epsilon delta tau query),
          Definition43PositiveParticleLabelAgreement firstView firstReduction →
          Definition43PositiveParticleLabelAgreement secondView secondReduction →
          ∀ first second : Fin M.lineCount,
            (secondView.data.incidence.cCollisionLineGraph secondView.wellFormed.atomsHaveTwoBottomPorts).SameComponent
                (secondView.particleLabelEquiv.symm first)
                  (secondView.particleLabelEquiv.symm second) ↔
              (firstView.data.incidence.cCollisionLineGraph firstView.wellFormed.atomsHaveTwoBottomPorts).SameComponent
                (firstView.particleLabelEquiv.symm first)
                  (firstView.particleLabelEquiv.symm second) := by
  filter_upwards [realization.ae_allClosedHistoryExtensions_noTerminalCollision_of_finiteCollisions
    hd he query finiteHistory] with initial noTerminal
  intro gamma delta firstHistory secondHistory firstView secondView
    firstReduction secondReduction firstLabels secondLabels first second
  have history : TrajectoryPrefixEquivalent query gamma delta :=
    firstHistory.trans secondHistory.symm
  exact positivePrefixCollisionGraphs_sameComponent_iff_of_sameHistory
    firstView secondView firstReduction secondReduction firstLabels secondLabels history
    (noTerminal gamma firstHistory) (noTerminal delta secondHistory) first second

end ModifiedDynamicsAERealization

end

end Boltzmann.HardSphere
