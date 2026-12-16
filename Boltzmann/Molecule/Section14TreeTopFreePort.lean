module

public import Boltzmann.Molecule.ActualForestRootedBlocks
public import Boltzmann.Molecule.Cutting.ToyComponents
public import Boltzmann.Molecule.Section14TwistFreeEnds

/-!
# Equation (14.7): an actual free top at every descendant-tree atom

The original descendant forest has at most one parent bond per atom,
including bond identity: parent uniqueness and the literal no-parallel-
bond clause prove this. At a top port an unavailable edge is either that
parent bond or the unique fixed root top. The root has no parent, so two
distinct original top ports cannot both be unavailable. This produces the
actual free top used by the paper's tree integration coordinates.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open Classical

noncomputable section

/-- A descendant tree has at most one actual parent bond at each atom,
retaining edge identity rather than only uniqueness of the parent atom. -/
theorem section14_tree_parent_bond_unique (M : RawIncidence)
    (acyclic : M.ParentAcyclic) (forest : M.NoBondCycle)
    (root : M.Atom) (allDescendants : M.descendantsOf root = Finset.univ)
    {child firstParent secondParent : M.Atom} {first second : M.Edge}
    (firstBond : M.ParentVia first firstParent child)
    (secondBond : M.ParentVia second secondParent child) : first = second := by
  have connected : (M.bondSimpleGraph Finset.univ).Preconnected := by
    rw [← allDescendants]
    exact M.toy_descendantsOf_preconnected root
  have member (atom : M.Atom) : atom ∈ M.descendantsIn Finset.univ root := by
    apply (M.toy_mem_descendantsIn_iff Finset.univ root atom).mpr
    refine ⟨Finset.mem_univ _, (M.mem_descendantsOf root atom).mp ?_⟩
    rw [allDescendants]
    exact Finset.mem_univ _
  have unique : ∀ {child first second : M.AtomIn (M.descendantsIn Finset.univ root)},
      M.Parent first.1 child.1 → M.Parent second.1 child.1 → first = second :=
    (ActualForestRootedBlocks.descendantsIn_nonempty_preconnected_oneParent
      M acyclic forest Finset.univ connected root (Finset.mem_univ _)).2.2
  have parents : firstParent = secondParent := congrArg Subtype.val
    (unique (child := ⟨child, member child⟩) (first := ⟨firstParent, member firstParent⟩)
      (second := ⟨secondParent, member secondParent⟩) ⟨first, firstBond⟩ ⟨second, secondBond⟩)
  subst secondParent
  exact forest.2.2 first second firstParent child (Or.inl firstBond) (Or.inl secondBond)

private theorem root_no_parent (M : RawIncidence) (acyclic : M.ParentAcyclic)
    (root : M.Atom) (allDescendants : M.descendantsOf root = Finset.univ) :
    ∀ parent : M.Atom, ¬ M.Parent parent root := by
  intro parent related
  have inside : parent ∈ M.descendantsOf root := by rw [allDescendants]; exact Finset.mem_univ _
  rcases (M.isDescendant_iff_eq_or_precedes parent root).mp
      ((M.mem_descendantsOf root parent).mp inside) with same | before
  · exact acyclic.parent_ne related same
  · exact acyclic.precedes_asymm (Relation.TransGen.single related) before

private theorem parent_of_top_bond (M : RawIncidence) (path : M.LinePathWellFormed)
    (current : M.Atom) (port : M.Port) (top : port ∈ M.topPortsAt current)
    (bond : M.edgeForm (M.portEdge port) = .bond) :
    ∃ parent : M.Atom, M.ParentVia (M.portEdge port) parent current := by
  let edge : M.BondEdge := ⟨M.portEdge port, bond⟩
  let bottom := path.bondOrientation.portOnSide edge .bottom
  refine ⟨M.portAtom bottom, bond, ?_, port, top, rfl⟩
  exact (M.edgeAtAtomOnSide_iff _ _ _).mpr
    ⟨bottom, rfl, path.bondOrientation.portSide_portOnSide edge .bottom,
      path.bondOrientation.portEdge_portOnSide edge .bottom⟩

private theorem nonfree_top_bond_or_root (M : RawIncidence) (path : M.LinePathWellFormed)
    (current : M.Atom) (rootPort : M.Port)
    (uniqueFixed : ∀ edge : M.Edge,
      M.edgeForm edge = .nonemptyEnd .fixed → edge = M.portEdge rootPort)
    (rootTop : M.portSide rootPort = .top)
    (port : M.Port) (top : port ∈ M.topPortsAt current)
    (notFree : M.edgeForm (M.portEdge port) ≠ .nonemptyEnd .free) :
    M.edgeForm (M.portEdge port) = .bond ∨ port = rootPort := by
  cases form : M.edgeForm (M.portEdge port) with
  | bond => exact Or.inl rfl
  | nonemptyEnd status =>
      cases status with
      | free => exact False.elim (notFree form)
      | fixed =>
          exact Or.inr (path.eq_port_of_same_edge_on_side (uniqueFixed _ form)
            ((M.mem_topPortsAt current port).mp top).2 rootTop)
  | emptyEnd =>
      exact False.elim (path.not_edgeAtAtomOnSide_of_emptyEnd form current .top ⟨port, top, rfl⟩)

/-- The two genuine top ports produce a free top port at EVERY original
atom of the descendant tree, with only the root top allowed to be fixed. -/
theorem section14_tree_exists_free_top_port (M : RawIncidence)
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic) (forest : M.NoBondCycle)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (root : M.Atom) (allDescendants : M.descendantsOf root = Finset.univ)
    (rootPort : M.Port) (rootPort_mem : rootPort ∈ M.topPortsAt root)
    (uniqueFixed : ∀ edge : M.Edge,
      M.edgeForm edge = .nonemptyEnd .fixed → edge = M.portEdge rootPort)
    (current : M.Atom) :
    ∃ port ∈ M.topPortsAt current, M.edgeForm (M.portEdge port) = .nonemptyEnd .free := by
  let p := presentations current
  have rootSide := ((M.mem_topPortsAt root rootPort).mp rootPort_mem).2
  have rootNoParent := root_no_parent M acyclic root allDescendants
  by_contra none
  have firstNotFree : M.edgeForm (M.portEdge p.topFirst) ≠ .nonemptyEnd .free :=
    fun free => none ⟨p.topFirst, p.topFirst_mem, free⟩
  have secondNotFree : M.edgeForm (M.portEdge p.topSecond) ≠ .nonemptyEnd .free :=
    fun free => none ⟨p.topSecond, p.topSecond_mem, free⟩
  have first := nonfree_top_bond_or_root M path current rootPort uniqueFixed rootSide
    p.topFirst p.topFirst_mem firstNotFree
  have second := nonfree_top_bond_or_root M path current rootPort uniqueFixed rootSide
    p.topSecond p.topSecond_mem secondNotFree
  rcases first with firstBond | firstRoot
  · rcases second with secondBond | secondRoot
    · obtain ⟨firstParent, firstVia⟩ := parent_of_top_bond M path current p.topFirst p.topFirst_mem firstBond
      obtain ⟨secondParent, secondVia⟩ := parent_of_top_bond M path current p.topSecond p.topSecond_mem secondBond
      have edges := M.section14_tree_parent_bond_unique acyclic forest root allDescendants firstVia secondVia
      exact p.topFirst_ne_second (path.eq_port_of_same_edge_on_side edges
        ((M.mem_topPortsAt current p.topFirst).mp p.topFirst_mem).2
        ((M.mem_topPortsAt current p.topSecond).mp p.topSecond_mem).2)
    · have currentRoot : current = root := by
        have atom := ((M.mem_topPortsAt current p.topSecond).mp p.topSecond_mem).1
        rw [secondRoot] at atom
        exact atom.symm.trans ((M.mem_topPortsAt root rootPort).mp rootPort_mem).1
      obtain ⟨parent, via⟩ := parent_of_top_bond M path current p.topFirst p.topFirst_mem firstBond
      exact rootNoParent parent (currentRoot ▸ ⟨M.portEdge p.topFirst, via⟩)
  · rcases second with secondBond | secondRoot
    · have currentRoot : current = root := by
        have atom := ((M.mem_topPortsAt current p.topFirst).mp p.topFirst_mem).1
        rw [firstRoot] at atom
        exact atom.symm.trans ((M.mem_topPortsAt root rootPort).mp rootPort_mem).1
      obtain ⟨parent, via⟩ := parent_of_top_bond M path current p.topSecond p.topSecond_mem secondBond
      exact rootNoParent parent (currentRoot ▸ ⟨M.portEdge p.topSecond, via⟩)
    · exact p.topFirst_ne_second (firstRoot.trans secondRoot.symm)

end

end Boltzmann.Molecule.RawIncidence
