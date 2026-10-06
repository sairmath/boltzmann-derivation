module

public import Boltzmann.Molecule.Governing
public import Boltzmann.Molecule.LineTraversalAtomOrder
public import Boltzmann.Molecule.LineCollisionGraph

/-!
# Uniqueness of the genuine Definition-3.17 next-atom step

Source: arXiv:2408.07818v3, Definition 3.1(2), Definition 3.5 and
Definition 3.17, printed pp.26--30. Along an ACTUAL oriented particle-line
traversal, any two incident atoms are comparable in the ancestor order.
Two atoms eligible after the SAME completed subset cannot be distinct on
one line: the later one's proper descendants would contain the earlier
one, contrary to that earlier atom being uncompleted.

Consequently the existing next-atom gate for a fixed physical unordered
pair has a UNIQUE witnessing atom. This is a genuine deterministic step
towards reconstructing a history-local prescribed rule. It does not
construct a reduction oracle, identify the completed subset from history,
or assert any flow locality, indicator identity, or equation (5.14).
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule
noncomputable section

namespace RawIncidence.LineTraversal

/-- Two atoms in the same actual oriented traversal are comparable by
the original parent-generated reflexive ancestor relation. -/
theorem section5_isAncestor_total_of_mem_atoms
    {M : RawIncidence} {incoming top : M.Edge} {start : M.Atom}
    (walk : M.LineTraversal incoming start top)
    {first second : M.Atom} (firstMem : first ∈ walk.atoms) (secondMem : second ∈ walk.atoms) :
    M.IsAncestor first second ∨ M.IsAncestor second first := by
  induction walk generalizing first second with
  | finish serial =>
      simp only [atoms, List.mem_singleton] at firstMem secondMem
      subst first
      subst second
      exact Or.inl (M.isAncestor_refl _)
  | @step incoming bond top child parent serial parentVia rest ih =>
      simp only [atoms, List.mem_cons] at firstMem secondMem
      rcases firstMem with rfl | firstMem
      · exact Or.inr ((LineTraversal.step serial parentVia rest).isAncestor_start_of_mem_atoms
          (by simpa only [atoms, List.mem_cons] using secondMem))
      · rcases secondMem with rfl | secondMem
        · exact Or.inl ((LineTraversal.step serial parentVia rest).isAncestor_start_of_mem_atoms
            (by simp only [atoms, List.mem_cons]; exact Or.inr firstMem))
        · exact ih firstMem secondMem

end RawIncidence.LineTraversal

namespace RawIncidence.LinePathWellFormed

/-- Physical atom incidence on a certified line is enough for ancestor
comparability; no artificial atom ordering is installed. -/
theorem section5_isAncestor_total_of_atomOnLine
    {M : RawIncidence} (path : M.LinePathWellFormed) {line : M.Line}
    {first second : M.Atom} (firstOn : M.AtomOnLine first line)
    (secondOn : M.AtomOnLine second line) :
    M.IsAncestor first second ∨ M.IsAncestor second first := by
  classical
  have nonempty : M.edgeForm (path.lineEnds.bottomEndOf line).1 ≠ .emptyEnd := by
    intro empty
    have member := (M.mem_atomsOnLine line first).mpr firstOn
    rw [M.atomsOnLine_eq_empty_of_bottom_emptyEnd path line empty] at member
    exact Finset.notMem_empty first member
  obtain ⟨_, start, walk, _edgesNodup, _atomsNodup, allEdges⟩ :=
    path.exists_traversal_of_bottom_not_emptyEnd line nonempty
  have firstMem : first ∈ walk.atoms := List.mem_toFinset.mp
    (M.atomsOnLine_subset_traversal_atoms path line walk allEdges
      ((M.mem_atomsOnLine line first).mpr firstOn))
  have secondMem : second ∈ walk.atoms := List.mem_toFinset.mp
    (M.atomsOnLine_subset_traversal_atoms path line walk allEdges
      ((M.mem_atomsOnLine line second).mpr secondOn))
  exact walk.section5_isAncestor_total_of_mem_atoms firstMem secondMem

end RawIncidence.LinePathWellFormed

/-- There cannot be two different enabled next atoms on one actual
particle line after the same completed atom subset. -/
theorem section5_enabledNextCollisionAtom_eq_of_sharedLine
    {data : MoleculeData} (path : data.incidence.LinePathWellFormed)
    {completed : AtomSubmolecule data} {first second : data.incidence.Atom}
    (firstReady : IsEnabledNextCollisionAtom data completed first)
    (secondReady : IsEnabledNextCollisionAtom data completed second)
    {line : data.incidence.Line} (firstOn : data.incidence.AtomOnLine first line)
    (secondOn : data.incidence.AtomOnLine second line) : first = second := by
  by_contra different
  rcases path.section5_isAncestor_total_of_atomOnLine firstOn secondOn with before | after
  · apply secondReady.2.1
    apply firstReady.2.2
    exact (mem_properDescendantsOf data first second).mpr
      ⟨fun equal => different equal.symm,
        (data.incidence.isDescendant_iff_isAncestor second first).mpr before⟩
  · apply firstReady.2.1
    apply secondReady.2.2
    exact (mem_properDescendantsOf data second first).mpr
      ⟨different, (data.incidence.isDescendant_iff_isAncestor first second).mpr after⟩

/-- The SAME physical unordered pair determines at most one enabled
atom; this uses label injectivity and actual incidence, not pair counting. -/
theorem section5_enabledNextCollisionAtom_eq_of_samePhysicalPair
    {data : MoleculeData} (path : data.incidence.LinePathWellFormed)
    (labels : NormalizedLineLabeling data.incidence)
    {completed : AtomSubmolecule data} (pair : HardSphere.DistinctParticlePair data.incidence.lineCount)
    {first second : data.incidence.Atom}
    (firstReady : IsEnabledNextCollisionAtom data completed first)
    (secondReady : IsEnabledNextCollisionAtom data completed second)
    (firstPair : NormalizedParticlePairIntersectsAtAtom data labels pair first)
    (secondPair : NormalizedParticlePairIntersectsAtAtom data labels pair second) :
    first = second := by
  obtain ⟨firstLine, otherLine, firstPairEq, firstOn, _otherOn⟩ := firstPair
  obtain ⟨secondLine, lastLine, secondPairEq, secondOn, lastOn⟩ := secondPair
  have member : labels firstLine ∈ Sym2.mk (labels secondLine) (labels lastLine) := by
    rw [← secondPairEq, firstPairEq]
    exact Sym2.mem_mk_left _ _
  rcases Sym2.mem_iff.mp member with equal | equal
  · have lineEqual : firstLine = secondLine := labels.injective equal
    exact section5_enabledNextCollisionAtom_eq_of_sharedLine path firstReady secondReady
      firstOn (lineEqual.symm ▸ secondOn)
  · have lineEqual : firstLine = lastLine := labels.injective equal
    exact section5_enabledNextCollisionAtom_eq_of_sharedLine path firstReady secondReady
      firstOn (lineEqual.symm ▸ lastOn)

/-- The EXISTING Definition-3.17 gate has a unique next-atom witness
whenever it is true. No history classification or governing oracle is assumed. -/
theorem section5_moleculePrescribedGate_iff_existsUnique
    {data : MoleculeData} (path : data.incidence.LinePathWellFormed)
    (labels : NormalizedLineLabeling data.incidence)
    (completed : AtomSubmolecule data)
    (pair : HardSphere.DistinctParticlePair data.incidence.lineCount) :
    MoleculePrescribedGate data labels completed pair ↔
      ∃! atom : data.incidence.Atom,
        IsEnabledNextCollisionAtom data completed atom ∧
          NormalizedParticlePairIntersectsAtAtom data labels pair atom := by
  constructor
  · rintro ⟨atom, ready, intersects⟩
    refine ⟨atom, ⟨ready, intersects⟩, ?_⟩
    intro other condition
    exact section5_enabledNextCollisionAtom_eq_of_samePhysicalPair
      path labels pair condition.1 ready condition.2 intersects
  · rintro ⟨atom, condition, _unique⟩
    exact ⟨atom, condition⟩

end
end Boltzmann.Molecule

