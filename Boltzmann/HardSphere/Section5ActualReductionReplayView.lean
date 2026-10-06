module

public import Boltzmann.HardSphere.Section5ConstructedHistoryReplayView
public import Boltzmann.Molecule.Section5AssociatedReductionPrefixReplay

/-!
# Constructed history views agree with every actual C-reduction prefix

Source: Definition 3.17, arXiv:2408.07818v3, p.30. For every query in the
original associated time range, the constructed finite-history view is
proved to equal the actual reduction's completedBefore subset. This uses
the actual event-to-replay theorem, not a supplied view-matching premise.
Two actual reductions of the SAME physical history with the SAME particle
chart therefore give the SAME completed subset, even if their future
trajectories and layer widths differ. Chart agreement remains explicit.
The converse relative geometric classification and Footnote-6 carrier
construction are not asserted by this forward identification.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.AssociatedTopologicalReduction
open Boltzmann.HardSphere
open scoped NNReal
noncomputable section

/-- The constructed history view is the genuine strictly-past subset of
an actual C-reduction, for every query in its original time range. -/
theorem section5ReplayView_eq_completedBefore
    {d : ℕ} {data : MoleculeData} {epsilon : ℝ} {tau : ℝ≥0}
    {gamma : RawTrajectory d data.incidence.lineCount} {query : ℝ≥0}
    (reduction : AssociatedTopologicalReduction data epsilon gamma tau)
    (regular : RegularTrajectoryOn epsilon gamma query)
    (queryBound : query ≤ associatedTransportTime data tau)
    (onlyC : data.IsCMolecule) :
    regular.section5ReplayView reduction.lineParticleEquiv =
      CMoleculePrefixReductionView.submolecule (reduction.completedBefore query) :=
  (section5FiniteReplayView_eq_submolecule_iff
    reduction.moleculeWellFormed.linePathWellFormed reduction.lineParticleEquiv
    regular.section5DistinctCollisionWord (reduction.completedBefore query)).mpr
      (reduction.section5_actualPrefix_replays_completedBefore regular queryBound onlyC)

/-- The constructed Boolean really evaluates the existing next-atom
gate on that SAME actual completed subset; no selector coherence remains. -/
theorem section5ReplayDecision_eq_completedBefore
    {d : ℕ} {data : MoleculeData} {epsilon : ℝ} {tau : ℝ≥0}
    {gamma : RawTrajectory d data.incidence.lineCount} {query : ℝ≥0}
    (reduction : AssociatedTopologicalReduction data epsilon gamma tau)
    (regular : RegularTrajectoryOn epsilon gamma query)
    (queryBound : query ≤ associatedTransportTime data tau)
    (onlyC : data.IsCMolecule)
    (pair : DistinctParticlePair data.incidence.lineCount) :
    regular.section5ReplayDecision reduction.lineParticleEquiv pair =
      (by classical exact decide (MoleculePrescribedGate data reduction.lineParticleEquiv
        (reduction.completedBefore query) pair)) := by
  unfold RegularTrajectoryOn.section5ReplayDecision
  rw [reduction.section5ReplayView_eq_completedBefore regular queryBound onlyC]
  rfl

/-- Actual same-history reductions with the same physical chart have
identical completed atoms, proved through their constructed replay views.
Neither future equality nor oracle-view coherence is assumed. -/
theorem section5_completedBefore_eq_of_sameHistory
    {d : ℕ} {data : MoleculeData} {epsilon : ℝ} {tau sigma query : ℝ≥0}
    {gamma delta : RawTrajectory d data.incidence.lineCount}
    (first : AssociatedTopologicalReduction data epsilon gamma tau)
    (second : AssociatedTopologicalReduction data epsilon delta sigma)
    (source : RegularTrajectoryOn epsilon gamma query)
    (target : RegularTrajectoryOn epsilon delta query)
    (firstBound : query ≤ associatedTransportTime data tau)
    (secondBound : query ≤ associatedTransportTime data sigma)
    (onlyC : data.IsCMolecule)
    (history : TrajectoryPrefixEquivalent query gamma delta)
    (sameChart : first.lineParticleEquiv = second.lineParticleEquiv) :
    first.completedBefore query = second.completedBefore query := by
  have sameView := history.section5ReplayView_eq source target first.lineParticleEquiv
  rw [first.section5ReplayView_eq_completedBefore source firstBound onlyC] at sameView
  rw [sameChart, second.section5ReplayView_eq_completedBefore target secondBound onlyC] at sameView
  exact CMoleculePrefixReductionView.submolecule.inj sameView

end
end Boltzmann.Molecule.AssociatedTopologicalReduction

