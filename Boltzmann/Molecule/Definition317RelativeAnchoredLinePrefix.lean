module

public import Boltzmann.Molecule.Definition317RelativeLineInterval
public import Boltzmann.Molecule.Definition317RelativeActualLineEvents
public import Boltzmann.Molecule.Definition317RelativePrefixEarlyCoverage
public import Boltzmann.Molecule.DescendantClosedLineTraversalPrefix

/-!
# Literal actual atom sets on original lines anchored in an earlier layer

An original line containing an atom strictly below the candidate's final
clipped layer has its first original atom retained. The candidate's derived
consecutive block therefore begins at that original first atom. Both the
candidate selection and the actual strict past are prefixes of the SAME
original atom list. Exact per-line event counts force these literal prefixes
to agree, including any retained final-layer atoms on that anchored line.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Definition317RelativeAnchoredLinePrefix
open Classical Boltzmann.HardSphere
open Definition317RelativeActualLineEvents Definition317RelativePrefixEarlyCoverage
open scoped NNReal
noncomputable section

private theorem filter_isPrefix_of_start_mem
    {d : ℕ} {ambient : MoleculeData} {epsilon : ℝ} {tau terminal : ℝ≥0}
    {labels : NormalizedLineLabeling ambient.incidence}
    {gamma : RawTrajectory d ambient.incidence.lineCount}
    {candidate : CompletedPrescribedCMoleculeReductionCandidate epsilon gamma tau terminal}
    {completed : AtomSubmolecule ambient}
    (relative : CompletedPrescribedCandidateSubmoleculeRealization labels candidate completed)
    {incoming top : ambient.incidence.Edge} {start : ambient.incidence.Atom}
    (walk : ambient.incidence.LineTraversal incoming start top)
    (nodup : walk.edges.Nodup)
    (topForm : ∃ status, ambient.incidence.edgeForm top = .nonemptyEnd status)
    (startKept : start ∈ completed) :
    (walk.atoms.filter (fun atom => decide (atom ∈ completed))).IsPrefix walk.atoms := by
  obtain ⟨before, kept, after, split, beforeOmitted, allKept, afterOmitted⟩ :=
    relative.retained_atoms_contiguous walk nodup topForm
  have beforeEmpty : before = [] := by
    cases before with
    | nil => rfl
    | cons first rest =>
      obtain ⟨tail, head⟩ := walk.exists_atoms_tail
      have equal : start = first := (List.cons.inj (head.symm.trans split)).1
      exact False.elim (beforeOmitted first (by simp) (equal ▸ startKept))
  rw [beforeEmpty, List.nil_append] at split
  have keptFilter : kept.filter (fun atom => decide (atom ∈ completed)) = kept :=
    List.filter_eq_self.mpr (fun atom member => by simpa only [decide_eq_true_eq] using allKept atom member)
  have afterFilter : after.filter (fun atom => decide (atom ∈ completed)) = [] :=
    List.filter_eq_nil_iff.mpr (fun atom member => by simpa only [decide_eq_true_eq] using afterOmitted atom member)
  have filtered : walk.atoms.filter (fun atom => decide (atom ∈ completed)) = kept := by
    rw [split, List.filter_append, keptFilter, afterFilter, List.append_nil]
  rw [filtered]
  exact List.prefix_iff_exists_eq_append.mpr ⟨after, split⟩

/-- If an original line has ANY atom strictly below the arbitrary
candidate's final clipped layer, then at the terminal query the candidate
retains EXACTLY the actual original strict-past atoms on that entire line.
Final-layer atoms on this line are included in the equality. This derives
the initial anchor from early-layer coverage, then uses actual event counts
and two prefixes of the same original nodup atom list. -/
theorem retained_line_eq_actual_of_early_atom
    {d : ℕ} {ambient : MoleculeData} {epsilon : ℝ} {tau : PositiveLayerWidth} {query : ℝ≥0}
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
    (line : ambient.incidence.Line) (earlyAtom : ambient.incidence.Atom)
    (onLine : ambient.incidence.AtomOnLine earlyAtom line)
    (early : (ambient.layers.atomLayer earlyAtom).1 - ambient.layers.bounds.ellLo + 1 <
      candidate.data.layers.bounds.ellHi) :
    completed ∩ ambient.incidence.atomsOnLine line =
      whole.completedBefore query ∩ ambient.incidence.atomsOnLine line := by
  let path := relative.submoleculeRealization.ambientWellFormed.linePathWellFormed
  have earlyOn : earlyAtom ∈ ambient.incidence.atomsOnLine line :=
    (ambient.incidence.mem_atomsOnLine _ _).mpr onLine
  have bottomNonempty : ambient.incidence.edgeForm (path.lineEnds.bottomEndOf line).1 ≠ .emptyEnd := by
    intro empty
    rw [ambient.incidence.atomsOnLine_eq_empty_of_bottom_emptyEnd path line empty] at earlyOn
    exact Finset.notMem_empty _ earlyOn
  obtain ⟨topNonempty, start, walk, edgesNodup, atomsNodup, exhaustive⟩ :=
    path.exists_traversal_of_bottom_not_emptyEnd line bottomNonempty
  have allAtoms : walk.atoms.toFinset = ambient.incidence.atomsOnLine line :=
    Finset.Subset.antisymm (ambient.incidence.traversal_atoms_subset_atomsOnLine line walk exhaustive)
      (ambient.incidence.atomsOnLine_subset_traversal_atoms path line walk exhaustive)
  have earlyMember : earlyAtom ∈ walk.atoms := by rwa [← allAtoms, List.mem_toFinset] at earlyOn
  have startEarly : (ambient.layers.atomLayer start).1 - ambient.layers.bounds.ellLo + 1 <
      candidate.data.layers.bounds.ellHi := by
    have earlier := walk.isAncestor_start_of_mem_atoms earlyMember
    rcases (ambient.incidence.isDescendant_iff_eq_or_precedes start earlyAtom).mp earlier with same | prior
    · simpa only [same] using early
    · have order := relative.submoleculeRealization.ambientWellFormed.layerWellFormed.atomLayer_le_of_precedes prior
      omega
  have startKept := all_early_layers_mem admissible relative whole onlyC bounded domain start startEarly
  have topForm : ∃ status,
      ambient.incidence.edgeForm (path.lineEnds.topEndOf line).1 = .nonemptyEnd status := by
    have endMember := ((ambient.incidence.mem_endEdgesOnSide .top _).mp
      (path.lineEnds.topEndOf line).2).1
    rcases (ambient.incidence.mem_endEdges _).mp endMember with free | fixed | empty
    · exact ⟨.free, free⟩
    · exact ⟨.fixed, fixed⟩
    · exact False.elim (topNonempty empty)
  have candidatePrefix := filter_isPrefix_of_start_mem relative walk edgesNodup topForm startKept
  have actualPrefix := walk.atoms_filter_isPrefix_of_descendantClosed (whole.completedBefore query)
    (whole.completedBefore_descendant_closed query)
  have filterSet (selection : Finset ambient.incidence.Atom) :
      (walk.atoms.filter (fun atom => decide (atom ∈ selection))).toFinset =
        selection ∩ ambient.incidence.atomsOnLine line := by
    ext atom
    simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq, Finset.mem_inter]
    have on : atom ∈ walk.atoms ↔ atom ∈ ambient.incidence.atomsOnLine line := by
      rw [← List.mem_toFinset, allAtoms]
    rw [on, and_comm]
  have sameCard := card_retained_atoms_on_line_eq_actual admissible relative whole onlyC bounded named line
  have sameLength : (walk.atoms.filter (fun atom => decide (atom ∈ completed))).length =
      (walk.atoms.filter (fun atom => decide (atom ∈ whole.completedBefore query))).length := by
    rw [← List.toFinset_card_of_nodup (atomsNodup.filter _),
      ← List.toFinset_card_of_nodup (atomsNodup.filter _), filterSet, filterSet]
    exact sameCard
  have sameList := (List.prefix_iff_eq_take.mp candidatePrefix).trans
    ((congrArg (fun count => walk.atoms.take count) sameLength).trans
      (List.prefix_iff_eq_take.mp actualPrefix).symm)
  exact (filterSet completed).symm.trans ((congrArg List.toFinset sameList).trans
    (filterSet (whole.completedBefore query)))

end
end Boltzmann.Molecule.Definition317RelativeAnchoredLinePrefix
