module

public import Boltzmann.Molecule.Definition317RelativeAllLineCut
public import Boltzmann.Molecule.Definition317RelativeEarlyCutPhases

/-!
# Exact all-line incidence and physical readers at actual early cuts

The derived candidate strict-time filter is the SAME original actual cut.
Consequently the constructed atom/port/full-edge equivalences compare their
canonical cuts, including every synthetic empty line. Actual clocks and all
atom-incident local phases commute through THESE SAME carrier maps.
Initial links, complete layer data and phases on empty lines remain separate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Definition317RelativeEarlyCutIncidence
open Classical Boltzmann.HardSphere MeasureTheory
open Definition317RelativePrefixEarlyTimeCut Definition317RelativeEarlyCutPhases
open Definition317RelativePrefixEarlyIdentity Definition317RelativeActualPrefixEvents
open scoped NNReal
noncomputable section

private theorem cutAtoms_time_filter
    {ambient target : MoleculeData} {completed : AtomSubmolecule ambient}
    (r : AtomSubmoleculeRealization ambient target completed)
    (times : target.incidence.Atom → ℝ≥0) (cutoff : ℝ≥0) :
    r.cutAtoms (Finset.univ.filter (fun atom => times atom < cutoff)) =
      (completed.attach.filter (fun atom => times (r.atomEquiv atom) < cutoff)).image Subtype.val := by
  ext atom
  constructor
  · intro member
    obtain ⟨other, chosen, rfl⟩ := Finset.mem_image.mp member
    refine Finset.mem_image.mpr ⟨r.atomEquiv.symm other,
      Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, ?_⟩, rfl⟩
    simpa only [Equiv.apply_symm_apply] using (Finset.mem_filter.mp chosen).2
  · intro member
    obtain ⟨original, chosen, rfl⟩ := Finset.mem_image.mp member
    exact Finset.mem_image.mpr ⟨r.atomEquiv original,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp chosen).2⟩,
      congrArg Subtype.val (r.atomEquiv.symm_apply_apply original)⟩

/-- The canonical all-line early cuts have exact atom, port and full edge
equivalences, commuting with kind, incidence, side, edge form, physical line
owner, SAME original atom clock and every atom-incident local phase. These
maps are constructed from the arbitrary relative candidate and actual past;
no cut alignment or link correspondence is an extra premise. -/
theorem early_cut_allLine_incidence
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
    let selected := Finset.univ.filter (fun atom => candidate.reduction.events.eventTime atom < cutoff)
    ∃ (atoms : RetainedSubmoleculeAtom ambient (whole.completedBefore cutoff) ≃
          RetainedSubmoleculeAtom candidate.data selected)
      (ports : RetainedSubmoleculePort ambient (whole.completedBefore cutoff) ≃
          RetainedSubmoleculePort candidate.data selected)
      (edges : ambient.AllLineAtomPrefixEdge (whole.completedBefore cutoff) ≃
          candidate.data.AllLineAtomPrefixEdge selected),
      (∀ atom, candidate.data.incidence.atomKind (atoms atom).1 = ambient.incidence.atomKind atom.1 ∧
        candidate.reduction.events.eventTime (atoms atom).1 = whole.events.eventTime atom.1) ∧
      (∀ port, (ports port).atom = atoms port.atom ∧
        candidate.data.incidence.portSide (ports port).1 = ambient.incidence.portSide port.1 ∧
        Sum.inl (ports port).edge = edges (.inl port.edge)) ∧
      (∀ edge, candidate.data.allLineAtomPrefixEdgeForm selected (edges edge) =
          ambient.allLineAtomPrefixEdgeForm (whole.completedBefore cutoff) edge ∧
        relative.lineRealization.lineEquiv (candidate.data.allLineAtomPrefixEdgeLine selected (edges edge)) =
          ambient.allLineAtomPrefixEdgeLine (whole.completedBefore cutoff) edge) ∧
      (∀ edge : RetainedSubmoleculeEdge ambient (whole.completedBefore cutoff),
        ∃ mapped : RetainedSubmoleculeEdge candidate.data selected,
          edges (.inl edge) = .inl mapped ∧
          (candidate.reduction.segmentPieceEquiv (candidate.data.incidence.maximalOvSegmentOf mapped.1)).1.virtualPhase =
            whole.localClockEdgePhase edge.1) := by
  let selected := Finset.univ.filter (fun atom => candidate.reduction.events.eventTime atom < cutoff)
  let r := relative.submoleculeRealization
  have cutEq : r.cutAtoms selected = whole.completedBefore cutoff :=
    (cutAtoms_time_filter r candidate.reduction.events.eventTime cutoff).trans
      (candidate_early_time_filter_eq_actual admissible relative whole onlyC bounded domain named cutoffBound)
  have clock (atom : RetainedSubmoleculeAtom ambient (r.cutAtoms selected)) :
      candidate.reduction.events.eventTime (r.cutAtomEquiv selected atom).1 = whole.events.eventTime atom.1 := by
    have member : atom.1 ∈ whole.completedBefore cutoff := cutEq ▸ atom.2
    have before : whole.events.eventTime atom.1 < cutoff := by
      simpa only [AssociatedTopologicalReduction.completedBefore, Finset.mem_filter,
        Finset.mem_univ, true_and] using member
    have early : (ambient.layers.atomLayer atom.1).1 - ambient.layers.bounds.ellLo + 1 <
        candidate.data.layers.bounds.ellHi := by
      by_contra denied
      have lowerIndex : candidate.data.layers.bounds.ellHi - 1 ≤
          (ambient.layers.atomLayer atom.1).1 - ambient.layers.bounds.ellLo := by omega
      have lowerTime : ((candidate.data.layers.bounds.ellHi - 1 : ℕ) : ℝ≥0) * tau.1 ≤
          (((ambient.layers.atomLayer atom.1).1 - ambient.layers.bounds.ellLo : ℕ) : ℝ≥0) * tau.1 :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast lowerIndex) zero_le
      exact (not_lt_of_ge (lowerTime.trans (whole.layer_time atom.1).1)) (before.trans_le cutoffBound)
    let retained : RetainedSubmoleculeAtom ambient completed := ⟨atom.1, r.cutAtoms_subset selected atom.2⟩
    have fixed := atomEquivActualCompleted_eq_self_of_early admissible relative whole onlyC bounded domain
      named retained early
    have timeRead := atomEquivActualCompleted_time admissible relative whole onlyC bounded retained
    rw [fixed] at timeRead
    exact timeRead.symm
  have phases (edge : RetainedSubmoleculeEdge ambient (r.cutAtoms selected)) :
      (candidate.reduction.segmentPieceEquiv (candidate.data.incidence.maximalOvSegmentOf
        (r.cutEdgeEquiv selected edge).1)).1.virtualPhase = whole.localClockEdgePhase edge.1 := by
    have retained : EdgeMeetsAtomSubmolecule ambient (whole.completedBefore cutoff) edge.1 := cutEq ▸ edge.2
    obtain ⟨_, phase⟩ := original_early_cut_edge_phase admissible relative whole onlyC bounded domain named
      cutoffBound ⟨edge.1, retained⟩
    exact phase
  change ∃ (atoms : RetainedSubmoleculeAtom ambient (whole.completedBefore cutoff) ≃ _)
      (ports : RetainedSubmoleculePort ambient (whole.completedBefore cutoff) ≃ _)
      (edges : ambient.AllLineAtomPrefixEdge (whole.completedBefore cutoff) ≃ _), _
  rw [← cutEq]
  refine ⟨r.cutAtomEquiv selected, r.cutPortEquiv selected, relative.cutAllLineEdgeEquiv selected, ?_, ?_, ?_, ?_⟩
  · intro atom
    exact ⟨(r.cut_incidence_readers selected).1 atom, clock atom⟩
  · intro port
    exact ⟨(r.cut_incidence_readers selected).2.1 port, (r.cut_incidence_readers selected).2.2.2 port,
      relative.cut_allLine_portEdge selected port⟩
  · exact relative.cut_allLine_edge_readers selected
  · intro edge
    exact ⟨r.cutEdgeEquiv selected edge, rfl, phases edge⟩

end
end Boltzmann.Molecule.Definition317RelativeEarlyCutIncidence
