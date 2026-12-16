module

public import Boltzmann.Molecule.Definition317RelativeInitialLinePrefix
public import Boltzmann.Molecule.Section5ActualReductionCollisionGate

/-!
# Actual strict-past readback of descendants required by a relative gate

If an original atom is enabled by a genuine relative candidate, every
direct predecessor line retains its original first atom. Exact line-prefix
readback then places each direct predecessor in the actual strict past and
excludes the enabled atom itself whenever it has a predecessor. Actual
descendant closure extends this to every proper descendant.
The only remaining alternative is an original atom with NO proper
descendants that is already in the actual past. That case is not discarded.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Definition317RelativeEnabledPast
open Classical Boltzmann.HardSphere
open Definition317RelativeInitialLinePrefix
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
variable (named : whole.lineParticleEquiv = labels)

include admissible relative whole onlyC bounded named

/-- Every line carrying an actual original parent bond below an enabled
atom has its exact whole-query actual prefix. The required first original
atom is retained by the gate's proper-descendant condition, without any
earlier-layer hypothesis or strict-domain assumption. -/
theorem enabled_parent_line_eq_actual
    {atom child : ambient.incidence.Atom} {edge : ambient.incidence.Edge}
    (ready : IsEnabledNextCollisionAtom ambient completed atom)
    (parent : ambient.incidence.ParentVia edge atom child) :
    completed ∩ ambient.incidence.atomsOnLine (ambient.incidence.lineOfEdge edge) =
      whole.completedBefore query ∩ ambient.incidence.atomsOnLine (ambient.incidence.lineOfEdge edge) := by
  let path := relative.submoleculeRealization.ambientWellFormed.linePathWellFormed
  let line := ambient.incidence.lineOfEdge edge
  have childOn : child ∈ ambient.incidence.atomsOnLine line :=
    (ambient.incidence.mem_atomsOnLine _ _).mpr (ambient.incidence.parentVia_atomsOnLine parent).2
  have bottomNonempty : ambient.incidence.edgeForm (path.lineEnds.bottomEndOf line).1 ≠ .emptyEnd := by
    intro empty
    rw [ambient.incidence.atomsOnLine_eq_empty_of_bottom_emptyEnd path line empty] at childOn
    exact Finset.notMem_empty _ childOn
  obtain ⟨_, start, walk, _, _, exhaustive⟩ :=
    path.exists_traversal_of_bottom_not_emptyEnd line bottomNonempty
  have childMember : child ∈ walk.atoms := by
    apply List.mem_toFinset.mp
    exact ambient.incidence.atomsOnLine_subset_traversal_atoms path line walk exhaustive childOn
  have prior : ambient.incidence.Precedes start atom :=
    Relation.TransGen.head' ⟨edge, parent⟩ (walk.isAncestor_start_of_mem_atoms childMember)
  have different : start ≠ atom := by
    intro same
    exact relative.submoleculeRealization.ambientWellFormed.parentAcyclic atom (same ▸ prior)
  have startKept : start ∈ completed := ready.2.2
    ((mem_properDescendantsOf ambient atom start).mpr ⟨different, prior.to_reflTransGen⟩)
  exact retained_line_eq_actual_of_bottom_atom admissible relative whole onlyC bounded named
    line start walk.edgeAtAtomOnSide_incoming startKept

private theorem enabled_direct_child_past
    {atom child : ambient.incidence.Atom}
    (ready : IsEnabledNextCollisionAtom ambient completed atom)
    (parent : ambient.incidence.Parent atom child) :
    child ∈ whole.completedBefore query ∧ atom ∉ whole.completedBefore query := by
  obtain ⟨edge, via⟩ := parent
  have same := enabled_parent_line_eq_actual admissible relative whole onlyC bounded named ready via
  have onLine := ambient.incidence.parentVia_atomsOnLine via
  have childKept : child ∈ completed := ready.2.2
    ((mem_properDescendantsOf ambient atom child).mpr
      ⟨(relative.submoleculeRealization.ambientWellFormed.parentAcyclic.parent_ne ⟨edge, via⟩).symm,
        ambient.incidence.isDescendant_of_parent ⟨edge, via⟩⟩)
  constructor
  · have retained : child ∈ completed ∩ ambient.incidence.atomsOnLine (ambient.incidence.lineOfEdge edge) :=
      Finset.mem_inter.mpr ⟨childKept, (ambient.incidence.mem_atomsOnLine _ _).mpr onLine.2⟩
    rw [same] at retained
    exact (Finset.mem_inter.mp retained).1
  · intro past
    have retained : atom ∈ whole.completedBefore query ∩ ambient.incidence.atomsOnLine (ambient.incidence.lineOfEdge edge) :=
      Finset.mem_inter.mpr ⟨past, (ambient.incidence.mem_atomsOnLine _ _).mpr onLine.1⟩
    rw [← same] at retained
    exact ready.2.1 (Finset.mem_inter.mp retained).1

/-- All proper original descendants required by an arbitrary relative
gate are ACTUALLY strictly past. A direct original parent step anchors its
line, and actual descendant closure handles the rest of the original path. -/
theorem properDescendants_mem_actual
    {atom : ambient.incidence.Atom}
    (ready : IsEnabledNextCollisionAtom ambient completed atom) :
    properDescendantsOf ambient atom ⊆ whole.completedBefore query := by
  intro descendant member
  obtain ⟨different, relation⟩ := (mem_properDescendantsOf ambient atom descendant).mp member
  rcases relation.cases_head with same | ⟨child, parent, rest⟩
  · exact False.elim (different same.symm)
  · exact whole.completedBefore_descendant_closed query
      (enabled_direct_child_past admissible relative whole onlyC bounded named ready parent).1 rest

/-- An arbitrary relative enabled atom is actually enabled, or it is an
already-past original atom with NO proper descendants. This is an exhaustive
derived alternative; the latter case is kept explicit rather than assumed
impossible or folded into a history-alignment premise. -/
theorem enabled_actual_or_initial_past
    {atom : ambient.incidence.Atom}
    (ready : IsEnabledNextCollisionAtom ambient completed atom) :
    IsEnabledNextCollisionAtom ambient (whole.completedBefore query) atom ∨
      (properDescendantsOf ambient atom = ∅ ∧ atom ∈ whole.completedBefore query) := by
  by_cases past : atom ∈ whole.completedBefore query
  · apply Or.inr
    refine ⟨Finset.eq_empty_iff_forall_notMem.mpr ?_, past⟩
    intro descendant member
    obtain ⟨different, relation⟩ := (mem_properDescendantsOf ambient atom descendant).mp member
    rcases relation.cases_head with same | ⟨child, parent, _⟩
    · exact different same.symm
    · exact (enabled_direct_child_past admissible relative whole onlyC bounded named ready parent).2 past
  · exact Or.inl ⟨ready.1, past, properDescendants_mem_actual admissible relative whole onlyC bounded named ready⟩

/-- A geometric gate witnessed by an atom with a proper original
descendant has the genuine reverse physical collision implication, even
inside the candidate's final layer. No strict-domain or early-anchor
hypothesis is used. The initial-atom alternative remains outside this lemma. -/
theorem collision_of_enabled_with_proper_descendant
    {atom : ambient.incidence.Atom}
    (ready : IsEnabledNextCollisionAtom ambient completed atom)
    (hasDescendant : (properDescendantsOf ambient atom).Nonempty)
    (pair : DistinctParticlePair ambient.incidence.lineCount)
    (atPair : NormalizedParticlePairIntersectsAtAtom ambient labels pair atom)
    (precollisional : ParticlePairPrecollisionalAt epsilon gamma query pair) :
    ParticlePairCollisionAt epsilon gamma query pair := by
  have actualReady : IsEnabledNextCollisionAtom ambient (whole.completedBefore query) atom := by
    rcases enabled_actual_or_initial_past admissible relative whole onlyC bounded named ready with actual | initial
    · exact actual
    · rw [initial.1] at hasDescendant
      exact False.elim (Finset.not_nonempty_empty hasDescendant)
  apply (whole.section5_particlePairCollision_iff_completedBeforeGate query bounded pair).mpr
  refine ⟨precollisional, atom, actualReady, ?_⟩
  simpa only [named] using atPair

end
end Boltzmann.Molecule.Definition317RelativeEnabledPast
