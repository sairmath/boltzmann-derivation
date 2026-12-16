module

public import Boltzmann.HardSphere.Section5TopologicalActualRestriction
public import Boltzmann.HardSphere.CanonicalCollisionWordOriginalReduction
public import Boltzmann.HardSphere.ActualCollisionFullOutgoingState
public import Boltzmann.HardSphere.ClusterExpansionExactComponentRealization

/-!
# Actual body events restrict to original complete components

The genuine component assembly and actual causal subsystem comparison
give identical closed histories. Their terminal noncollision and full
phase continuity are derived, so the existing closed-history transport
preserves the original GLOBAL maximal pieces and every particle name.
Thus an actual ambient body event implies the actual component body event
on one full-input conull set before all compatible component restrictions.
No local reduction, regularity, isolation or history-equality premise is
assumed. The converse gluing and no-cross equivalence remain separate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule
open scoped NNReal
noncomputable section

/-- The original actual body event passes to every genuine complete
component restriction with its original physical labels. The one input
exceptional set is chosen before all molecules and all restrictions. -/
theorem ae_actualTopologicalMoleculeEvent_componentRestriction
    {d N : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (Lambda Gamma : ℕ) (tau : PositiveLayerWidth) :
    ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      ∀ (ell : ℕ) (source target : Definition53OneLayerCMolecule N ell)
        (components : Finset source.data.incidence.MoleculeComponent)
        (restriction : ComponentRestrictionRealization source.data target.data components),
        (∀ line, target.particleLabel line = source.particleLabel (restriction.lineEquiv.symm line).1) →
        actualTopologicalMoleculeEvent hd positive Lambda Gamma tau.1 source initial →
        actualTopologicalMoleculeEvent hd positive Lambda Gamma tau.1 target initial := by
  filter_upwards [ae_allTopologicalMolecules_componentHistory (N := N) hd positive Lambda Gamma tau,
    ae_componentPartialTrajectory_eq_restriction (N := N) hd positive Lambda Gamma,
    ae_allSubset_certificates (N := N) hd positive Lambda Gamma,
    ae_allSubset_noCollisionAt (N := N) hd positive Lambda Gamma tau.1]
    with initial histories compare certificates noTerminal
  intro ell source target components restriction labels event
  obtain ⟨witness⟩ := event
  obtain ⟨gamma, reduction, admissible, named, domain, reads⟩ :=
    histories ell source witness target.data components restriction
  have actualReads := compare ell source target components restriction labels tau.1 witness
  let delta := moleculePartialTrajectory hd positive Lambda Gamma target initial
  have history : TrajectoryPrefixEquivalent (associatedTransportTime target.data tau.1) gamma delta := by
    apply trajectoryPrefixEquivalent_iff.mpr
    intro query bounded
    rw [target.associatedTransportTime_eq] at bounded
    funext particle
    obtain ⟨line, rfl⟩ := (Identity.equivFin : target.data.incidence.Line ≃ _).surjective particle
    exact (reads query bounded line).trans (actualReads query bounded line).symm
  have noSource : ¬ CollisionAt epsilon gamma (associatedTransportTime target.data tau.1) := by
    intro collision
    let occurrence : CollisionOccurrenceOn epsilon gamma (associatedTransportTime target.data tau.1) :=
      ⟨_, ⟨zero_le, le_rfl⟩, collision⟩
    let atom := reduction.events.collisionEquiv.symm occurrence
    have equal : reduction.events.eventTime atom.1 = associatedTransportTime target.data tau.1 := by
      rw [reduction.events.collision_time]
      exact congrArg CollisionOccurrenceOn.time (reduction.events.collisionEquiv.apply_symm_apply occurrence)
    have before := (definition73AllEdgeClockOrigin_symm_time_mem_localWindows target.data tau
      (reduction.absoluteClockEdgePhase, reduction.absoluteClockAtomTimes) domain atom.1).2.2
    change reduction.absoluteClockAtomTimes atom.1 - reduction.realClockOrigin < _ at before
    rw [AssociatedTopologicalReduction.absoluteClockAtomTimes, add_sub_cancel_right, equal] at before
    exact (lt_irrefl _) before
  obtain ⟨certificate, selected, _regular⟩ := certificates target.particleSet
  have conjugation : TrajectoryConjugate delta certificate.trajectory target.lineToSubsetIndexEquiv := by
    rw [selected]
    intro time particle
    rfl
  have targetAdmissible : AdmissibleTrajectory epsilon delta :=
    conjugation.symm.admissibleTrajectory_map certificate.admissible
  have noTarget : ¬ CollisionAt epsilon delta (associatedTransportTime target.data tau.1) := by
    intro collision
    have nativeCollision := (conjugation.collisionAt_iff epsilon _).mp collision
    rw [selected, target.associatedTransportTime_eq] at nativeCollision
    exact noTerminal target.particleSet nativeCollision
  have noOverlap : IsEmpty target.data.incidence.OverlapAtom := by
    refine ⟨fun atom => ?_⟩
    have impossible := (target.isCMolecule atom.1).symm.trans atom.2
    cases impossible
  let transported := reduction.transportClosedHistoryOfNoOverlapAtoms history
    (continuousAt_pi.mp (admissible.continuousAt_of_not_collisionAt noSource))
    (continuousAt_pi.mp (targetAdmissible.continuousAt_of_not_collisionAt noTarget))
    noSource noTarget noOverlap
    (conjugation.symm.admissibleTrajectoryOn_map
      (admissibleTrajectoryOn_of_admissibleTrajectory certificate.admissible
        certificate.freeFlightTrajectory (associatedReductionTimeWindow target.data tau.1)))
  refine ⟨{ reduction := transported, particleLines := ?_ }⟩
  intro edge
  change (transported.segmentPieceEquiv (target.data.incidence.maximalOvSegmentOf edge)).1.particle = _
  rw [reduction.transportClosedHistoryOfNoOverlapAtoms_particle]
  rw [reduction.segmentPiece_particle_eq_lineParticle]
  exact DFunLike.congr_fun named (target.data.incidence.lineOfEdge edge)

/-- In particular, every original component in any exact Definition 5.5
family satisfies its actual body event when the ambient molecule does.
The canonical component extraction is an existing instance of this family. -/
theorem ae_actualTopologicalMoleculeEvent_components
    {d N : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (Lambda Gamma : ℕ) (tau : PositiveLayerWidth) :
    ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      ∀ (ell k : ℕ) (ambient : Definition55FullOneLayerCMolecule N ell)
        (family : Definition55IndexedComponentFamily (k := k)
          (Definition55ExactComponentRealization N ell) ambient),
        actualTopologicalMoleculeEvent hd positive Lambda Gamma tau.1 ambient.1 initial →
        ∀ index, actualTopologicalMoleculeEvent hd positive Lambda Gamma tau.1
          (family.component index) initial := by
  filter_upwards [ae_actualTopologicalMoleculeEvent_componentRestriction (N := N)
    hd positive Lambda Gamma tau] with initial restricts
  intro ell k ambient family event index
  obtain ⟨restriction, labels⟩ := family.realizesComponent index
  apply restricts ell ambient.1 (family.component index) {family.componentEquiv index} restriction
    (fun line => ?_) event
  simpa only [Equiv.apply_symm_apply] using labels (restriction.lineEquiv.symm line)

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
