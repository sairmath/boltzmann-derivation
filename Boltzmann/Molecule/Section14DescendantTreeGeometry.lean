module

public import Boltzmann.Molecule.Section14RootBoundaryGeometry
public import Boltzmann.Molecule.Section14TreeParticleCount
public import Boltzmann.Molecule.Cutting.MultigraphCycle

/-!
# Original descendant-tree geometry for the Section 14 integration chart

Zero original recollision number supplies the full forest property,
including loops and parallel bonds. Descendant paths supply connectivity.
The paper's root boundary convention preserves individual bond witnesses,
the forest and all descendants. These are producers from original geometry,
not additional certificates for the desired integral estimate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical

noncomputable section

/-- Zero recollision number on an actual descendant tree rules out every
bond cycle, including loops and parallel original bonds. -/
theorem RawIncidence.section14_descendantTree_forest (M : RawIncidence)
    (path : M.LinePathWellFormed) (root : M.Atom)
    (allDescendants : M.descendantsOf root = Finset.univ)
    (rhoZero : M.recollisionNumber path.bondOrientation Finset.univ = 0) :
    M.NoBondCycle := by
  have rootConnected (atom : M.Atom) : M.OvConnected root atom := by
    have member : atom ∈ M.descendantsOf root := by
      rw [allDescendants]
      exact Finset.mem_univ _
    have chain := (M.mem_descendantsOf root atom).mp member
    exact Relation.ReflTransGen.mono (fun parent child step =>
      M.ovAdjacent_of_ovParent (M.ovParent_of_parent step)) root atom chain
  have connected : M.IsOvConnected Finset.univ := by
    intro first _ second _
    exact M.ovConnected_trans (M.ovConnected_symm (rootConnected first)) (rootConnected second)
  apply (M.mgcNoBondCycle_iff_not_isCyclic path path.bondOrientation ⟨root⟩ connected).mpr
  change ¬ 0 < M.recollisionNumber path.bondOrientation Finset.univ
  rw [rhoZero]
  exact lt_irrefl 0

namespace LabeledMolecule

variable (M : LabeledMolecule)
  (uniqueRoot : MoleculeData.HasUniqueRootLabeledOne M)
  (connected : ∀ line : M.data.incidence.Line,
    HardSphere.definition57ExactComponentOfLine M (M.section14RootLine uniqueRoot) =
      HardSphere.definition57ExactComponentOfLine M line)
  (hasAtom : Nonempty M.data.incidence.Atom)

/-- Every original parent bond retains its edge identity under the paper's
root boundary convention. -/
theorem section14RootBoundary_parentVia_iff (edge : M.data.incidence.Edge)
    (parent child : M.data.incidence.Atom) :
    (M.section14RootBoundary uniqueRoot connected hasAtom).data.incidence.ParentVia edge parent child ↔
      M.data.incidence.ParentVia edge parent child := by
  have bonds :
      (M.section14RootBoundary uniqueRoot connected hasAtom).data.incidence.edgeForm edge = .bond ↔
        M.data.incidence.edgeForm edge = .bond := by
    change (if edge ∈ ({(M.wellFormed.lineEndWellFormed.topEndOf
      (M.section14RootLine uniqueRoot)).1} : Finset M.data.incidence.Edge)
      then EdgeForm.nonemptyEnd .fixed else
        match M.data.incidence.edgeForm edge with
        | .nonemptyEnd _ => .nonemptyEnd .free
        | form => form) = .bond ↔ _
    split_ifs with marked
    · have same := Finset.mem_singleton.mp marked
      have endpoint := ((M.data.incidence.isTopEnd_iff _).mp
        (M.wellFormed.lineEndWellFormed.topEndOf (M.section14RootLine uniqueRoot)).2).1
      have original : edge ∈ M.data.incidence.endEdges := same.symm ▸ endpoint
      rcases (M.data.incidence.mem_endEdges edge).mp original with form | form | form <;>
        simp only [form, reduceCtorEq]
    · cases M.data.incidence.edgeForm edge <;> simp
  exact and_congr bonds Iff.rfl

/-- The original forest survives the prescribed root-end decoration. -/
theorem section14RootBoundary_forest (forest : M.data.incidence.NoBondCycle) :
    (M.section14RootBoundary uniqueRoot connected hasAtom).data.incidence.NoBondCycle := by
  let B := M.section14RootBoundary uniqueRoot connected hasAtom
  have between (edge : M.data.incidence.Edge) (first second : M.data.incidence.Atom) :
      B.data.incidence.BondBetween edge first second ↔ M.data.incidence.BondBetween edge first second :=
    or_congr (M.section14RootBoundary_parentVia_iff uniqueRoot connected hasAtom edge first second)
      (M.section14RootBoundary_parentVia_iff uniqueRoot connected hasAtom edge second first)
  have graphs : B.data.incidence.bondGraph = M.data.incidence.bondGraph := by
    ext first second
    simp only [RawIncidence.bondGraph_adj_iff, between]
    rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [graphs]
    exact forest.1
  · intro edge atom related
    exact forest.2.1 edge atom ((between edge atom atom).mp related)
  · intro first second parent child hfirst hsecond
    exact forest.2.2 first second parent child
      ((between first parent child).mp hfirst) ((between second parent child).mp hsecond)

/-- The entire actual descendant tree remains the same under the root
boundary convention, on original atom identities. -/
theorem section14RootBoundary_allDescendants (root : M.data.incidence.Atom)
    (allDescendants : M.data.incidence.descendantsOf root = Finset.univ) :
    (M.section14RootBoundary uniqueRoot connected hasAtom).data.incidence.descendantsOf root = Finset.univ := by
  apply Finset.eq_univ_of_forall
  intro atom
  apply ((M.section14RootBoundary uniqueRoot connected hasAtom).data.incidence.mem_descendantsOf root atom).mpr
  have member : atom ∈ M.data.incidence.descendantsOf root := by
    rw [allDescendants]
    exact Finset.mem_univ _
  exact Relation.ReflTransGen.mono (fun parent child step =>
    (M.section14RootBoundary_parent_iff uniqueRoot connected hasAtom parent child).mpr step)
    root atom ((M.data.incidence.mem_descendantsOf root atom).mp member)

end LabeledMolecule

end

end Boltzmann.Molecule
