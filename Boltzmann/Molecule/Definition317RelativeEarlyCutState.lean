module

public import Boltzmann.Molecule.Definition317RelativeEarlyCutIncidence
public import Boltzmann.Molecule.Definition317RelativeInitialBottomPhases
public import Boltzmann.Molecule.AllLineAtomPrefixRegularState

/-!
# All-edge local state readback through actual early-cut incidence maps

The canonical cut restrictions now agree on EVERY edge phase through the
SAME full edge equivalence: retained original incident edges and synthetic
empty edges. Empty edges read the actual original bottom initial phases.
All actual atom clocks, kinds, ports, sides, forms and full physical owners
remain in the same conclusion. No initial-link or layer isomorphism is used.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Definition317RelativeEarlyCutState
open Classical Boltzmann.HardSphere MeasureTheory
open Definition317RelativeEarlyCutIncidence Definition317RelativeInitialBottomPhases
open scoped NNReal
noncomputable section

private theorem induced_form_ne_empty
    {data : MoleculeData} (wf : data.WellFormed)
    {selected : AtomSubmolecule data} {edge : data.incidence.Edge} {form : EdgeForm}
    (induced : AtomSubmoleculeInducedEdgeForm data selected edge form) : form ≠ .emptyEnd := by
  cases induced with
  | internalBond => exact EdgeForm.noConfusion
  | crossingBond => exact EdgeForm.noConfusion
  | inheritedEnd _ meets =>
      exact fun empty => emptyEnd_not_edgeMeetsAtomSubmolecule wf selected edge empty meets

/-- Exact canonical early-cut state readers on ALL edges and original
atoms, together with the same complete incidence maps. Synthetic empty
edges retain their original bottom phase, never a default phase. -/
theorem early_cut_allLine_state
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
      (∀ edge,
        (candidate.data.allLineAtomPrefixRealAssociatedState candidate.reduction.moleculeWellFormed selected
          ((fun e => (candidate.reduction.segmentPieceEquiv (candidate.data.incidence.maximalOvSegmentOf e)).1.virtualPhase),
            fun atom => (candidate.reduction.events.eventTime atom : ℝ))).1
          (candidate.data.allLineAtomPrefixEdgeEquivIdentity selected (edges edge)) =
        (ambient.allLineAtomPrefixRealAssociatedState whole.moleculeWellFormed (whole.completedBefore cutoff)
          (whole.localClockEdgePhase, fun atom => (whole.events.eventTime atom : ℝ))).1
          (ambient.allLineAtomPrefixEdgeEquivIdentity (whole.completedBefore cutoff) edge)) := by
  let selected := Finset.univ.filter (fun atom => candidate.reduction.events.eventTime atom < cutoff)
  obtain ⟨atoms, ports, edges, atomReaders, portReaders, edgeReaders, phases⟩ :=
    early_cut_allLine_incidence admissible relative whole onlyC bounded domain named cutoffBound
  refine ⟨atoms, ports, edges, atomReaders, portReaders, edgeReaders, ?_⟩
  intro edge
  cases edge with
  | inl edge =>
      obtain ⟨mapped, equal, phase⟩ := phases edge
      rw [equal, candidate.data.allLineAtomPrefixRealAssociatedState_retained,
        ambient.allLineAtomPrefixRealAssociatedState_retained]
      exact phase
  | inr line =>
      rcases imageEq : edges (.inr line) with mapped | mappedLine
      · have form := (edgeReaders (.inr line)).1
        rw [imageEq] at form
        exact False.elim (induced_form_ne_empty candidate.reduction.moleculeWellFormed
          (candidate.data.allLineAtomPrefixEdgeForm_retained selected mapped) form)
      · have owner := (edgeReaders (.inr line)).2
        rw [imageEq] at owner
        change relative.lineRealization.lineEquiv mappedLine.1 = line.1 at owner
        rw [candidate.data.allLineAtomPrefixRealAssociatedState_synthetic,
          ambient.allLineAtomPrefixRealAssociatedState_synthetic]
        exact (bottom_local_phase relative.lineRealization whole named mappedLine.1).trans
          (congrArg (fun originalLine => whole.localClockEdgePhase
            (whole.moleculeWellFormed.lineEndWellFormed.bottomEndOf originalLine).1) owner)

end
end Boltzmann.Molecule.Definition317RelativeEarlyCutState
