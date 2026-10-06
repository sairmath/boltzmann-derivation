module

public import Boltzmann.Molecule.Definition317RelativeAnchoredPortPhases
public import Boltzmann.Molecule.Definition317RelativePrefixEarlyTimeCut

/-!
# Complete original atom-incident phase readback at every early strict cut

At or before the START of the candidate's final clipped layer, every edge
meeting the actual original strict-past atom set is retained by the arbitrary
candidate, and its candidate piece has the SAME original local-clock phase.
Both incident boundary edges are included. Empty lines, which have no atomic
port, remain outside this atom-incident statement.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Definition317RelativeEarlyCutPhases
open Classical Boltzmann.HardSphere MeasureTheory
open Definition317RelativePrefixEarlyCoverage Definition317RelativeAnchoredPortPhases
open scoped NNReal
noncomputable section

/-- EVERY actual original edge incident to the strict cut before or at
the final layer's START survives in the candidate with its SAME local-clock
phase. The edge's retained candidate incidence is constructed, not assumed;
both incoming and outgoing cut-boundary edges are covered. -/
theorem original_early_cut_edge_phase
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
    (cutoffBound : cutoff ≤ ((candidate.data.layers.bounds.ellHi - 1 : ℕ) : ℝ≥0) * tau.1)
    (edge : RetainedSubmoleculeEdge ambient (whole.completedBefore cutoff)) :
    ∃ retained : EdgeMeetsAtomSubmolecule ambient completed edge.1,
      (candidate.reduction.segmentPieceEquiv (candidate.data.incidence.maximalOvSegmentOf
        (relative.submoleculeRealization.edgeEquiv ⟨edge.1, retained⟩).1)).1.virtualPhase =
          whole.localClockEdgePhase edge.1 := by
  obtain ⟨port, portEdge, before⟩ := edge.2
  have clockBefore : whole.events.eventTime (ambient.incidence.portAtom port) < cutoff := by
    simpa only [AssociatedTopologicalReduction.completedBefore, Finset.mem_filter,
      Finset.mem_univ, true_and] using before
  have early : (ambient.layers.atomLayer (ambient.incidence.portAtom port)).1 -
      ambient.layers.bounds.ellLo + 1 < candidate.data.layers.bounds.ellHi := by
    by_contra denied
    have layerBound : candidate.data.layers.bounds.ellHi - 1 ≤
        (ambient.layers.atomLayer (ambient.incidence.portAtom port)).1 - ambient.layers.bounds.ellLo := by omega
    have timeBound : ((candidate.data.layers.bounds.ellHi - 1 : ℕ) : ℝ≥0) * tau.1 ≤
        (((ambient.layers.atomLayer (ambient.incidence.portAtom port)).1 - ambient.layers.bounds.ellLo : ℕ) : ℝ≥0) * tau.1 :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast layerBound) zero_le
    exact (not_lt_of_ge (timeBound.trans (whole.layer_time (ambient.incidence.portAtom port)).1))
      (clockBefore.trans_le cutoffBound)
  have atomRetained := all_early_layers_mem admissible relative whole onlyC bounded domain
    (ambient.incidence.portAtom port) early
  let retainedPort : RetainedSubmoleculePort ambient completed := ⟨port, atomRetained⟩
  have retained : EdgeMeetsAtomSubmolecule ambient completed edge.1 := ⟨port, portEdge, atomRetained⟩
  have sameEdge : retainedPort.edge = ⟨edge.1, retained⟩ := Subtype.ext portEdge
  have onLine : ambient.incidence.AtomOnLine (ambient.incidence.portAtom port)
      (ambient.incidence.lineOfEdge (ambient.incidence.portEdge port)) := ⟨port, rfl, rfl⟩
  have phase := actual_local_phase_at_anchored_atom_port admissible relative whole onlyC bounded domain named
    (ambient.incidence.lineOfEdge (ambient.incidence.portEdge port)) (ambient.incidence.portAtom port)
    onLine early retainedPort onLine
  rw [sameEdge] at phase
  exact ⟨retained, by simpa only [retainedPort, portEdge] using phase⟩

/-- ONE original physical-input conull set gives all original early-cut
incident edge phases for ALL actual C-readers, globally admissible paths,
queries, candidates and cuts. A zero cut is included with its empty carrier. -/
theorem ae_actualReduction_early_cut_edge_phases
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
              ∀ edge : RetainedSubmoleculeEdge ambient (whole.completedBefore cutoff),
                ∃ retained : EdgeMeetsAtomSubmolecule ambient completed edge.1,
                  (candidate.reduction.segmentPieceEquiv (candidate.data.incidence.maximalOvSegmentOf
                    (relative.submoleculeRealization.edgeEquiv ⟨edge.1, retained⟩).1)).1.virtualPhase =
                      whole.localClockEdgePhase edge.1 := by
  filter_upwards [wf.parentAcyclic.definition73AtomLinearization.ae_definition73PhysicalInitial_actualReduction_regularContact_domain_injective
    wf.linePathWellFormed wf.definition73AtomBranchPresentationFamily hd positive tau] with initial generic
  intro gamma whole initialized admissible query bounded candidate completed relative cutoff cutoffBound edge
  exact original_early_cut_edge_phase admissible relative whole onlyC bounded
    (generic gamma whole initialized).2.1 rfl cutoffBound edge

end
end Boltzmann.Molecule.Definition317RelativeEarlyCutPhases
