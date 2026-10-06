module

public import Boltzmann.Molecule.Section14DescendantSubmoleculeTree
public import Boltzmann.Molecule.LineTraversalAtomOrder

/-!
# Proposition 14.4: disjoint original particle variables of the two branches

The two original child branches have disjoint particle-line carriers. An
absent child retains exactly its original root-bottom line as a one-particle
zero-atom branch. Thus both nonempty subtrees and the actual leaf cases are
included in the source variable separation required by (14.20).
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule
open Classical
noncomputable section

private theorem traversal_comparable {M : RawIncidence} {incoming top : M.Edge} {start : M.Atom}
    (walk : M.LineTraversal incoming start top) {first second : M.Atom}
    (firstMember : first ∈ walk.atoms) (secondMember : second ∈ walk.atoms) :
    M.IsDescendant first second ∨ M.IsDescendant second first := by
  induction walk generalizing first second with
  | finish serial =>
      simp only [RawIncidence.LineTraversal.atoms, List.mem_singleton] at firstMember secondMember
      subst first
      subst second
      exact Or.inl (M.isDescendant_refl _)
  | @step incoming bond top child parent serial via rest ih =>
      simp only [RawIncidence.LineTraversal.atoms, List.mem_cons] at firstMember secondMember
      rcases firstMember with rfl | firstMember
      · exact Or.inl ((RawIncidence.LineTraversal.step serial via rest).isAncestor_start_of_mem_atoms
          (List.mem_cons.mpr secondMember))
      · rcases secondMember with rfl | secondMember
        · exact Or.inr ((RawIncidence.LineTraversal.step serial via rest).isAncestor_start_of_mem_atoms
            (List.mem_cons_of_mem _ firstMember))
        · exact ih firstMember secondMember

/-- Original atoms on the same actual particle line are comparable in the
original descendant relation; no replacement tree ordering is assumed. -/
theorem RawIncidence.section14_same_line_comparable (M : RawIncidence)
    (path : M.LinePathWellFormed) (line : M.Line) (first second : M.Atom)
    (firstOnLine : M.AtomOnLine first line) (secondOnLine : M.AtomOnLine second line) :
    M.IsDescendant first second ∨ M.IsDescendant second first := by
  have notEmpty : M.edgeForm (path.lineEnds.bottomEndOf line).1 ≠ .emptyEnd := by
    intro empty
    have member := (M.mem_atomsOnLine line first).mpr firstOnLine
    rw [M.atomsOnLine_eq_empty_of_bottom_emptyEnd path line empty] at member
    exact Finset.notMem_empty first member
  obtain ⟨_, _, walk, _, _, edges⟩ := path.exists_traversal_of_bottom_not_emptyEnd line notEmpty
  exact traversal_comparable walk
    (List.mem_toFinset.mp (M.atomsOnLine_subset_traversal_atoms path line walk edges
      ((M.mem_atomsOnLine line first).mpr firstOnLine)))
    (List.mem_toFinset.mp (M.atomsOnLine_subset_traversal_atoms path line walk edges
      ((M.mem_atomsOnLine line second).mpr secondOnLine)))

namespace LabeledMolecule

/-- Actual branch lines, including the original one-particle line when
the corresponding root bottom port has no child. -/
def section14OriginalBranchLines (M : LabeledMolecule) (root : M.data.incidence.Atom)
    (presentation : M.data.incidence.Definition73AtomBranchPresentation root)
    (slot : Fin 2) : Finset M.data.incidence.Line :=
  match M.section14OriginalChildAtSlot root presentation slot with
  | none => {M.data.incidence.lineOfEdge (M.data.incidence.portEdge
      (if slot = 0 then presentation.bottomFirst else presentation.bottomSecond))}
  | some child => Finset.univ.filter
      (M.data.incidence.LineIntersectsAtomSet (M.data.incidence.descendantsOf child))

/-- A missing root child leaves a line whose only original atom is the root.
Its lower part therefore is precisely an atomless input branch. -/
theorem section14_absent_child_line_only_root (M : LabeledMolecule) (root : M.data.incidence.Atom)
    (allDescendants : M.data.incidence.descendantsOf root = Finset.univ)
    (presentation : M.data.incidence.Definition73AtomBranchPresentation root)
    (slot : Fin 2) (absent : M.section14OriginalChildAtSlot root presentation slot = none)
    (atom : M.data.incidence.Atom)
    (onLine : M.data.incidence.AtomOnLine atom (M.data.incidence.lineOfEdge (M.data.incidence.portEdge
      (if slot = 0 then presentation.bottomFirst else presentation.bottomSecond)))) : atom = root := by
  let N := M.data.incidence
  let port := if slot = 0 then presentation.bottomFirst else presentation.bottomSecond
  let edge := N.portEdge port
  have member : port ∈ N.bottomPortsAt root := by
    dsimp only [port]
    split_ifs
    · exact presentation.bottomFirst_mem
    · exact presentation.bottomSecond_mem
  have incidence : N.EdgeAtAtomOnSide root .bottom edge := RawIncidence.edgeAtAtomOnBottom_portEdge member
  have notBond : N.edgeForm edge ≠ .bond := by
    intro bond
    change (if hb : N.edgeForm edge = .bond then
      some (M.wellFormed.bondOrientation.childAtom ⟨edge, hb⟩) else none) = none at absent
    rw [dite_eq_left bond] at absent
    cases absent
  have notEmpty : N.edgeForm edge ≠ .emptyEnd :=
    N.edgeForm_ne_emptyEnd_of_edgeAtAtomOnSide M.wellFormed.linePathWellFormed.emptyEndArity incidence
  have isBottom : N.IsBottomEnd edge := by
    have endForm : edge ∈ N.endEdges := by
      cases form : N.edgeForm edge with
      | bond => exact False.elim (notBond form)
      | emptyEnd => exact False.elim (notEmpty form)
      | nonemptyEnd status =>
          cases status
          · exact (N.mem_endEdges edge).mpr (Or.inl form)
          · exact (N.mem_endEdges edge).mpr (Or.inr (Or.inl form))
    exact (N.isBottomEnd_iff edge).mpr ⟨endForm, Or.inr
      ⟨port, (N.mem_portsOfEdge edge port).mpr rfl, (N.mem_bottomPortsAt root port).mp member |>.2⟩⟩
  have bottom := congrArg Subtype.val
    (M.wellFormed.lineEndWellFormed.bottomEndOf_lineOfEdge ⟨edge, isBottom⟩)
  have bottomNonempty : N.edgeForm (M.wellFormed.lineEndWellFormed.bottomEndOf (N.lineOfEdge edge)).1 ≠ .emptyEnd :=
    bottom.symm ▸ notEmpty
  obtain ⟨_, start, walk, _, _, edges⟩ :=
    M.wellFormed.linePathWellFormed.exists_traversal_of_bottom_not_emptyEnd (N.lineOfEdge edge) bottomNonempty
  have incoming := walk.edgeAtAtomOnSide_incoming
  rw [bottom] at incoming
  have startEqual : start = root := M.wellFormed.linePathWellFormed.eq_atom_of_edgeAtAtomOnSide incoming incidence
  have atomMember := List.mem_toFinset.mp (N.atomsOnLine_subset_traversal_atoms
    M.wellFormed.linePathWellFormed (N.lineOfEdge edge) walk edges
    ((N.mem_atomsOnLine (N.lineOfEdge edge) atom).mpr onLine))
  have rootBelow : N.IsDescendant root atom := startEqual ▸ walk.isAncestor_start_of_mem_atoms atomMember
  have atomBelow : N.IsDescendant atom root := (N.mem_descendantsOf root atom).mp (by
    rw [allDescendants]; exact Finset.mem_univ _)
  rcases (N.isDescendant_iff_eq_or_precedes atom root).mp atomBelow with equal | forward
  · exact equal
  · rcases (N.isDescendant_iff_eq_or_precedes root atom).mp rootBelow with equal | backward
    · exact equal.symm
    · exact False.elim (M.wellFormed.parentAcyclic.precedes_asymm forward backward)

/-- The two branch source line carriers are disjoint, including every
leaf/unary case and every original particle identity. -/
theorem section14_original_branch_lines_disjoint (M : LabeledMolecule)
    (root : M.data.incidence.Atom)
    (allDescendants : M.data.incidence.descendantsOf root = Finset.univ)
    (rhoZero : M.data.incidence.recollisionNumber M.wellFormed.bondOrientation Finset.univ = 0)
    (presentation : M.data.incidence.Definition73AtomBranchPresentation root) :
    Disjoint (M.section14OriginalBranchLines root presentation 0)
      (M.section14OriginalBranchLines root presentation 1) := by
  have rootAbsent (slot : Fin 2) (child : M.data.incidence.Atom)
      (occupied : M.section14OriginalChildAtSlot root presentation slot = some child) :
      root ∉ M.data.incidence.descendantsOf child := by
    intro member
    have parent := (M.section14_parent_iff_original_child_slot root child presentation).mpr ⟨slot, occupied⟩
    exact M.wellFormed.parentAcyclic root
      (Relation.TransGen.head' parent ((M.data.incidence.mem_descendantsOf child root).mp member))
  apply Finset.disjoint_left.mpr
  intro line firstLine secondLine
  cases first : M.section14OriginalChildAtSlot root presentation 0 with
  | none =>
      have owner : line = M.data.incidence.lineOfEdge (M.data.incidence.portEdge presentation.bottomFirst) := by
        simpa only [section14OriginalBranchLines, first, ite_true, Finset.mem_singleton] using firstLine
      cases second : M.section14OriginalChildAtSlot root presentation 1 with
      | none =>
          have otherOwner : line = M.data.incidence.lineOfEdge (M.data.incidence.portEdge presentation.bottomSecond) := by
            simpa only [section14OriginalBranchLines, second, show (1 : Fin 2) ≠ 0 by decide, ite_false, Finset.mem_singleton] using secondLine
          let pair : M.data.incidence.BottomPortPair root :=
            ⟨presentation.bottomFirst, presentation.bottomSecond,
              presentation.bottomFirst_ne_second, presentation.bottomPortsAt_eq_pair⟩
          exact pair.lineOfPortEdge_ne M.wellFormed.linePathWellFormed (owner.symm.trans otherOwner)
      | some secondChild =>
          have intersects : M.data.incidence.LineIntersectsAtomSet (M.data.incidence.descendantsOf secondChild) line := by
            simpa only [section14OriginalBranchLines, second, Finset.mem_filter, Finset.mem_univ, true_and] using secondLine
          obtain ⟨atom, below, atomOnLine⟩ := intersects
          have equal := M.section14_absent_child_line_only_root root allDescendants presentation 0 first atom
            (owner ▸ atomOnLine)
          exact rootAbsent 1 secondChild second (equal ▸ below)
  | some firstChild =>
      have intersects : M.data.incidence.LineIntersectsAtomSet (M.data.incidence.descendantsOf firstChild) line := by
        simpa only [section14OriginalBranchLines, first, Finset.mem_filter, Finset.mem_univ, true_and] using firstLine
      obtain ⟨firstAtom, firstBelow, firstOnLine⟩ := intersects
      cases second : M.section14OriginalChildAtSlot root presentation 1 with
      | none =>
          have owner : line = M.data.incidence.lineOfEdge (M.data.incidence.portEdge presentation.bottomSecond) := by
            simpa only [section14OriginalBranchLines, second, show (1 : Fin 2) ≠ 0 by decide, ite_false, Finset.mem_singleton] using secondLine
          have equal := M.section14_absent_child_line_only_root root allDescendants presentation 1 second firstAtom
            (owner ▸ firstOnLine)
          exact rootAbsent 0 firstChild first (equal ▸ firstBelow)
      | some secondChild =>
          have secondIntersects : M.data.incidence.LineIntersectsAtomSet (M.data.incidence.descendantsOf secondChild) line := by
            simpa only [section14OriginalBranchLines, second, Finset.mem_filter, Finset.mem_univ, true_and] using secondLine
          obtain ⟨secondAtom, secondBelow, secondOnLine⟩ := secondIntersects
          have disjoint := (M.section14_original_binary_root_split root allDescendants rhoZero presentation).1
          have firstSelected : firstAtom ∈ M.section14OriginalChildDescendants root presentation 0 := by
            simpa only [section14OriginalChildDescendants, first] using firstBelow
          have secondSelected : secondAtom ∈ M.section14OriginalChildDescendants root presentation 1 := by
            simpa only [section14OriginalChildDescendants, second] using secondBelow
          rcases M.data.incidence.section14_same_line_comparable M.wellFormed.linePathWellFormed
            line firstAtom secondAtom firstOnLine secondOnLine with forward | backward
          · exact Finset.disjoint_left.mp disjoint firstSelected
              (M.section14OriginalChildDescendants_closed root presentation 1 secondSelected forward)
          · exact Finset.disjoint_left.mp disjoint
              (M.section14OriginalChildDescendants_closed root presentation 0 firstSelected backward) secondSelected

end LabeledMolecule
end
end Boltzmann.Molecule
