module

public import Boltzmann.Molecule.Section14GraftBranchGeometry
public import Boltzmann.Molecule.EmptyLineMolecule

/-! # Proposition 14.4: original certified sources of graft branches

The absent branch uses the existing one-particle empty incidence. Occupied
branches use the exact original representatives. These maps recover their
existing path certificates for the literal root-graft construction.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14GraftBranch
open Classical
noncomputable section

/-- The original certified incidence behind a branch, including the
paper's zero-order single input particle. -/
def source : Section14TreeBranchClass → RawIncidence
  | none => RawIncidence.emptyLineIncidence
  | some ⟨_, treeClass⟩ => treeClass.out.1.data.incidence

/-- The source's original particle paths, produced in both branch cases. -/
theorem source_path (branch : Section14TreeBranchClass) : (source branch).LinePathWellFormed := by
  cases branch with
  | none => exact RawIncidence.emptyLineIncidence_linePathWellFormed
  | some branch => obtain ⟨n, treeClass⟩ := branch; exact treeClass.out.1.wellFormed.linePathWellFormed

private def unitIdentity (kind : CarrierKind) : Unit ≃ Identity kind 1 where
  toFun _ := ⟨0⟩
  invFun _ := ()
  left_inv value := by cases value; rfl
  right_inv value := by apply Identity.equivFin.injective; exact Subsingleton.elim _ _

/-- Exact correspondence with the original source atom identity. -/
def sourceAtomEquiv (branch : Section14TreeBranchClass) : Atom branch ≃ (source branch).Atom := by
  cases branch with
  | none =>
      letI : IsEmpty (Identity .atom 0) := ⟨fun value => value.val.elim0⟩
      exact Equiv.equivOfIsEmpty Empty (Identity .atom 0)
  | some branch => obtain ⟨n, treeClass⟩ := branch; exact Equiv.refl _

/-- Exact correspondence with the original source edge identity. -/
def sourceEdgeEquiv (branch : Section14TreeBranchClass) : Edge branch ≃ (source branch).Edge := by
  cases branch with
  | none => exact unitIdentity .edge
  | some branch => obtain ⟨n, treeClass⟩ := branch; exact Equiv.refl _

/-- Exact correspondence with the original source port identity. -/
def sourcePortEquiv (branch : Section14TreeBranchClass) : Port branch ≃ (source branch).Port := by
  cases branch with
  | none =>
      letI : IsEmpty (Identity .port 0) := ⟨fun value => value.val.elim0⟩
      exact Equiv.equivOfIsEmpty Empty (Identity .port 0)
  | some branch => obtain ⟨n, treeClass⟩ := branch; exact Equiv.refl _

/-- Exact correspondence with the original source particle identity. -/
def sourceLineEquiv (branch : Section14TreeBranchClass) : Line branch ≃ (source branch).Line := by
  cases branch with
  | none => exact unitIdentity .line
  | some branch => obtain ⟨n, treeClass⟩ := branch; exact Equiv.refl _

/-- The source port atom is the retained original atom. -/
theorem source_portAtom (branch : Section14TreeBranchClass) (port : Port branch) :
    (source branch).portAtom (sourcePortEquiv branch port) = sourceAtomEquiv branch (portAtom branch port) := by
  cases branch with
  | none => exact Empty.elim port
  | some branch => obtain ⟨n, treeClass⟩ := branch; rfl

/-- The source port edge is the retained original edge. -/
theorem source_portEdge (branch : Section14TreeBranchClass) (port : Port branch) :
    (source branch).portEdge (sourcePortEquiv branch port) = sourceEdgeEquiv branch (portEdge branch port) := by
  cases branch with
  | none => exact Empty.elim port
  | some branch => obtain ⟨n, treeClass⟩ := branch; rfl

/-- The source port side is unchanged. -/
theorem source_portSide (branch : Section14TreeBranchClass) (port : Port branch) :
    (source branch).portSide (sourcePortEquiv branch port) = portSide branch port := by
  cases branch with
  | none => exact Empty.elim port
  | some branch => obtain ⟨n, treeClass⟩ := branch; rfl

/-- Every source edge has the retained original particle owner. -/
theorem source_lineOfEdge (branch : Section14TreeBranchClass) (edge : Edge branch) :
    (source branch).lineOfEdge (sourceEdgeEquiv branch edge) = sourceLineEquiv branch (lineOfEdge branch edge) := by
  cases branch with
  | none => cases edge; rfl
  | some branch => obtain ⟨n, treeClass⟩ := branch; rfl

/-- The incoming branch edge is exactly the original source top end. -/
theorem source_rootEdge (branch : Section14TreeBranchClass) :
    sourceEdgeEquiv branch (rootEdge branch) =
      ((source_path branch).lineEnds.topEndOf (sourceLineEquiv branch (rootLine branch))).val := by
  cases branch with
  | none => exact RawIncidence.emptyLineIncidence_edge_subsingleton _ _
  | some branch => obtain ⟨n, treeClass⟩ := branch; rfl

/-- Every original bond survives the root attachment as the same bond. -/
theorem source_bond (branch : Section14TreeBranchClass) (edge : Edge branch)
    (bond : (source branch).edgeForm (sourceEdgeEquiv branch edge) = .bond) :
    edgeForm branch edge = .bond := by
  cases branch with
  | none => cases bond
  | some branch =>
      obtain ⟨n, treeClass⟩ := branch
      have notIncoming : edge ≠ rootEdge (some ⟨n, treeClass⟩) := by
        intro equal
        have fixed := (treeClass.out.2.fixedRootEnd edge).mpr equal
        change treeClass.out.1.data.incidence.edgeForm edge = .bond at bond
        rw [fixed] at bond
        cases bond
      exact (ite_eq_right notIncoming).trans bond

/-- Away from the incoming edge, attachment preserves the original form. -/
theorem source_edgeForm_of_ne_root (branch : Section14TreeBranchClass) (edge : Edge branch)
    (notIncoming : edge ≠ rootEdge branch) :
    edgeForm branch edge = (source branch).edgeForm (sourceEdgeEquiv branch edge) := by
  cases branch with
  | none => exact False.elim (notIncoming (by cases edge; rfl))
  | some branch => obtain ⟨n, treeClass⟩ := branch; exact ite_eq_right notIncoming

end
end Boltzmann.Molecule.Section14GraftBranch
