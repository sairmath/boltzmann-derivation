module

public import Boltzmann.Molecule.Section14GraftSourceRoot

/-! # Proposition 14.4: all edges and particles of an occupied source meet its atoms -/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14GraftBranch
open Classical
noncomputable section

variable (branch : Section14TreeBranchClass) (occupied : branch ≠ none)

/-- The original C/O kind is unchanged by the source carrier identification. -/
theorem source_atomKind (atom : Atom branch) :
    (source branch).atomKind (sourceAtomEquiv branch atom) = atomKind branch atom := by
  cases branch with
  | none => exact Empty.elim atom
  | some branch => obtain ⟨n, treeClass⟩ := branch; rfl

include occupied

/-- The occupied original source has its fixed end on its original root edge. -/
theorem source_root_fixed : (source branch).edgeForm (sourceEdgeEquiv branch (rootEdge branch)) =
    .nonemptyEnd .fixed := by
  cases branch with
  | none => exact False.elim (occupied rfl)
  | some branch => obtain ⟨n, treeClass⟩ := branch; exact (treeClass.out.2.fixedRootEnd _).mpr rfl

/-- Every edge in an occupied original source has an original port. -/
theorem source_portEdge_surjective : Function.Surjective (source branch).portEdge := by
  intro edge
  obtain ⟨edge, rfl⟩ := (sourceEdgeEquiv branch).surjective edge
  by_cases incoming : edge = rootEdge branch
  · subst edge
    obtain ⟨port, _, _, attached⟩ := (RawIncidence.edgeAtAtomOnSide_iff _ _ _ _).mp (sourceRoot_top branch occupied)
    exact ⟨port, attached⟩
  · have port : ∃ port : Port branch, portEdge branch port = edge := by
      cases form : edgeForm branch edge with
      | emptyEnd => exact False.elim (edgeForm_ne_empty branch edge form)
      | bond => obtain ⟨port, attached, _⟩ := bond_top_port branch edge form; exact ⟨port, attached⟩
      | nonemptyEnd status =>
          obtain ⟨port, attached, _⟩ := nonempty_port_unique branch edge status form incoming
          exact ⟨port, attached⟩
    obtain ⟨port, attached⟩ := port
    exact ⟨sourcePortEquiv branch port,
      (source_portEdge branch port).trans (congrArg (sourceEdgeEquiv branch) attached)⟩

/-- Every original source particle is the owner of an original port. -/
theorem source_portLine_surjective : Function.Surjective (fun port : (source branch).Port =>
    (source branch).lineOfEdge ((source branch).portEdge port)) := by
  intro line
  let bottom := (source_path branch).lineEnds.bottomEndOf line
  obtain ⟨port, attached⟩ := source_portEdge_surjective branch occupied bottom.val
  exact ⟨port, (congrArg (source branch).lineOfEdge attached).trans
    ((source_path branch).lineEnds.lineOfEdge_bottomEndOf line)⟩

end
end Boltzmann.Molecule.Section14GraftBranch
