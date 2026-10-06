module

public import Boltzmann.Molecule.Governing
public import Boltzmann.Molecule.LineCollisionGraph

/-!
# Uniqueness of the next prescribed atom on an actual particle pair

Atoms on one certified particle line occur in its genuine child-to-parent
traversal. Two different such atoms are therefore comparable by proper
descent. If both were enabled over the same completed subset, the lower
one would already be completed, contradicting freshness.

The physical pair is unordered and its normalized line labeling is a
genuine equivalence. Only `LinePathWellFormed` is required: acyclicity,
layer order and numerical counts are not needed for this freshness argument.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

private theorem pairwise_comparable {α : Type*} {relation : α → α → Prop}
    {values : List α} (ordered : values.Pairwise relation) {a b : α}
    (first : a ∈ values) (second : b ∈ values) :
    a = b ∨ relation a b ∨ relation b a := by
  induction values with
  | nil => simp at first
  | cons head tail ih =>
      obtain ⟨headRel, tailRel⟩ := List.pairwise_cons.mp ordered
      rcases List.mem_cons.mp first with firstHead | firstTail
      · rcases List.mem_cons.mp second with secondHead | secondTail
        · exact Or.inl (firstHead.trans secondHead.symm)
        · exact Or.inr (Or.inl (firstHead.symm ▸ headRel _ secondTail))
      · rcases List.mem_cons.mp second with secondHead | secondTail
        · exact Or.inr (Or.inr (secondHead.symm ▸ headRel _ firstTail))
        · exact ih tailRel firstTail secondTail

/-- The literal traversal compares any two atoms on the same particle line
by the source's proper-descendant order, without comparing their counts. -/
theorem RawIncidence.alexander_eq_or_precedes_of_atoms_on_line
    (M : RawIncidence) (hpath : M.LinePathWellFormed)
    {line : M.Line} {a b : M.Atom}
    (first : M.AtomOnLine a line) (second : M.AtomOnLine b line) :
    a = b ∨ M.Precedes a b ∨ M.Precedes b a := by
  classical
  have firstMember := (M.mem_atomsOnLine line a).mpr first
  have secondMember := (M.mem_atomsOnLine line b).mpr second
  have nonempty : M.edgeForm (hpath.lineEnds.bottomEndOf line).1 ≠ .emptyEnd := by
    intro empty
    rw [M.atomsOnLine_eq_empty_of_bottom_emptyEnd hpath line empty] at firstMember
    exact Finset.notMem_empty a firstMember
  obtain ⟨_top, _start, walk, _edges, _atoms, exhaustive⟩ :=
    hpath.exists_traversal_of_bottom_not_emptyEnd line nonempty
  have contained := M.atomsOnLine_subset_traversal_atoms hpath line walk exhaustive
  have ordered : walk.atoms.Pairwise (Relation.TransGen M.Child) :=
    List.isChain_iff_pairwise.mp
      (walk.atoms_isChain_child.imp (fun _ _ step => Relation.TransGen.single step))
  rcases pairwise_comparable ordered
    (List.mem_toFinset.mp (contained firstMember))
    (List.mem_toFinset.mp (contained secondMember)) with same | before | after
  · exact Or.inl same
  · exact Or.inr (Or.inl ((M.precedes_iff_transGen_child a b).mpr before))
  · exact Or.inr (Or.inr ((M.precedes_iff_transGen_child b a).mpr after))

/-- Two enabled atoms meeting the same literal line must coincide, since
otherwise one is a required completed proper descendant of the other. -/
theorem IsEnabledNextCollisionAtom.eq_of_common_line
    {data : MoleculeData} (hpath : data.incidence.LinePathWellFormed)
    {completed : AtomSubmolecule data} {a b : data.incidence.Atom}
    (first : IsEnabledNextCollisionAtom data completed a)
    (second : IsEnabledNextCollisionAtom data completed b)
    {line : data.incidence.Line}
    (firstOn : data.incidence.AtomOnLine a line)
    (secondOn : data.incidence.AtomOnLine b line) : a = b := by
  by_contra different
  rcases data.incidence.alexander_eq_or_precedes_of_atoms_on_line hpath firstOn secondOn with
    same | before | after
  · exact different same
  · exact first.2.1 (second.2.2 ((mem_properDescendantsOf data b a).mpr
      ⟨different, before.to_reflTransGen⟩))
  · exact second.2.1 (first.2.2 ((mem_properDescendantsOf data a b).mpr
      ⟨Ne.symm different, after.to_reflTransGen⟩))

/-- The next enabled source atom for a fixed unordered physical particle
pair is unique. Both presentations of that pair are explicitly allowed. -/
theorem IsEnabledNextCollisionAtom.eq_of_same_particlePair
    {data : MoleculeData} (hpath : data.incidence.LinePathWellFormed)
    (labels : NormalizedLineLabeling data.incidence)
    {completed : AtomSubmolecule data} {a b : data.incidence.Atom}
    (first : IsEnabledNextCollisionAtom data completed a)
    (second : IsEnabledNextCollisionAtom data completed b)
    {pair : Boltzmann.HardSphere.DistinctParticlePair data.incidence.lineCount}
    (firstPair : NormalizedParticlePairIntersectsAtAtom data labels pair a)
    (secondPair : NormalizedParticlePairIntersectsAtAtom data labels pair b) : a = b := by
  obtain ⟨left, right, firstEq, firstLines⟩ := firstPair
  obtain ⟨otherLeft, otherRight, secondEq, secondLines⟩ := secondPair
  rcases Sym2.eq_iff.mp (firstEq.symm.trans secondEq) with same | swapped
  · have equal := labels.injective same.1
    exact first.eq_of_common_line hpath second firstLines.1 (equal ▸ secondLines.1)
  · have equal := labels.injective swapped.1
    exact first.eq_of_common_line hpath second firstLines.1 (equal ▸ secondLines.2)

end Boltzmann.Molecule
