module

public import Boltzmann.HardSphere.AlexanderPrescribedWordParse

/-!
# Source order of a parsed incoming atom prefix

The next-atom test implies that all retained atoms are C-atoms and that
the retained subset is closed under actual parent descent. Consequently
its positions in every genuine child-to-parent line traversal form an
initial segment. This rules out holes or several disjoint retained pieces
on one source line, before constructing the prefix's edges or boundary.

No arbitrary-history reduction certificate, parent acyclicity, layer index
or physical collision-count bound is assumed. Empty prefixes are included.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

/-- Every atom actually inserted by the complete word parse is a C-atom. -/
theorem AlexanderPrescribedWordParse.atomKind_eq_C_of_mem
    {data : MoleculeData} {labels : NormalizedLineLabeling data.incidence}
    {word : List (AlexanderBackwardPair data.incidence.lineCount)}
    {completed : AtomSubmolecule data}
    (parsed : AlexanderPrescribedWordParse data labels word completed)
    {atom : data.incidence.Atom} (member : atom ∈ completed) :
    data.incidence.atomKind atom = .C := by
  induction word generalizing completed with
  | nil =>
      have empty : completed = ∅ := parsed
      exact False.elim (Finset.notMem_empty atom (empty ▸ member))
  | cons pair word ih =>
      obtain ⟨earlier, next, old, enabled, _incident, rfl⟩ := parsed
      rcases Finset.mem_insert.mp member with equal | earlierMember
      · exact equal.symm ▸ enabled.1
      · exact ih old earlierMember

/-- Every actual descendant of a retained atom is already retained, by
the printed proper-descendant condition at each fresh insertion. -/
theorem AlexanderPrescribedWordParse.descendant_mem
    {data : MoleculeData} {labels : NormalizedLineLabeling data.incidence}
    {word : List (AlexanderBackwardPair data.incidence.lineCount)}
    {completed : AtomSubmolecule data}
    (parsed : AlexanderPrescribedWordParse data labels word completed)
    {atom lower : data.incidence.Atom} (member : atom ∈ completed)
    (descendant : data.incidence.IsDescendant lower atom) : lower ∈ completed := by
  induction word generalizing completed with
  | nil =>
      have empty : completed = ∅ := parsed
      exact False.elim (Finset.notMem_empty atom (empty ▸ member))
  | cons pair word ih =>
      obtain ⟨earlier, next, old, enabled, _incident, rfl⟩ := parsed
      rcases Finset.mem_insert.mp member with equal | earlierMember
      · subst atom
        by_cases same : lower = next
        · exact same ▸ Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem
            (enabled.2.2 ((mem_properDescendantsOf data next lower).mpr ⟨same, descendant⟩))
      · exact Finset.mem_insert_of_mem (ih old earlierMember)

/-- The retained positions of any genuine line traversal form an initial
segment in its actual bottom-to-top order; there are no omitted lower atoms. -/
theorem AlexanderPrescribedWordParse.traversal_initialSegment
    {data : MoleculeData} {labels : NormalizedLineLabeling data.incidence}
    {word : List (AlexanderBackwardPair data.incidence.lineCount)}
    {completed : AtomSubmolecule data}
    (parsed : AlexanderPrescribedWordParse data labels word completed)
    {incoming top : data.incidence.Edge} {start : data.incidence.Atom}
    (walk : data.incidence.LineTraversal incoming start top)
    (lower upper : Fin walk.atoms.length) (order : lower ≤ upper)
    (member : walk.atoms.get upper ∈ completed) : walk.atoms.get lower ∈ completed := by
  rcases lt_or_eq_of_le order with before | rfl
  · have ordered : walk.atoms.Pairwise (Relation.TransGen data.incidence.Child) :=
      List.isChain_iff_pairwise.mp
        (walk.atoms_isChain_child.imp (fun _ _ step => Relation.TransGen.single step))
    exact parsed.descendant_mem member
      (((data.incidence.transGen_child_iff_parent _ _).mp
        (ordered.rel_get_of_lt before)).to_reflTransGen)
  · exact member

end Boltzmann.HardSphere
