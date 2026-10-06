module

public import Boltzmann.Molecule.Section14GraftMolecule
public import Boltzmann.Molecule.Section14GraftDescendants

/-! # Proposition 14.4: actual whole-component connectivity and intrinsic graft root -/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14Graft
open Classical
noncomputable section

variable (branches : Fin 2 → Section14TreeBranchClass) (kind : AtomKind)

private theorem component_along {first last : (incidence branches kind).Atom}
    (path : Relation.ReflTransGen (incidence branches kind).Parent first last) :
    (∀ edge side, (incidence branches kind).EdgeAtAtomOnSide first side edge →
      (incidence branches kind).moleculeComponentOfEdge (newTopEdge branches kind 0) =
        (incidence branches kind).moleculeComponentOfEdge edge) →
    ∀ edge side, (incidence branches kind).EdgeAtAtomOnSide last side edge →
      (incidence branches kind).moleculeComponentOfEdge (newTopEdge branches kind 0) =
        (incidence branches kind).moleculeComponentOfEdge edge := by
  induction path with
  | refl => exact fun initial => initial
  | tail path step ih =>
      intro initial edge side atEdge
      obtain ⟨bond, _, atParent, atChild⟩ := step
      exact (ih initial bond .bottom atParent).trans
        (((incidence branches kind).moleculeComponentOfEdge_eq_iff bond edge).mpr
          (Relation.EqvGen.rel _ _ ⟨_, .top, side, atChild, atEdge⟩))

private theorem incident_component (atom : (incidence branches kind).Atom)
    (edge : (incidence branches kind).Edge) (side : Side)
    (atAtom : (incidence branches kind).EdgeAtAtomOnSide atom side edge) :
    (incidence branches kind).moleculeComponentOfEdge (newTopEdge branches kind 0) =
      (incidence branches kind).moleculeComponentOfEdge edge := by
  have path := ((incidence branches kind).mem_descendantsOf (newRootAtom branches kind) atom).mp
    (show atom ∈ (incidence branches kind).descendantsOf (newRootAtom branches kind) by
      rw [allDescendants]; exact Finset.mem_univ _)
  apply component_along branches kind path ?_ edge side atAtom
  intro first firstSide atRoot
  exact ((incidence branches kind).moleculeComponentOfEdge_eq_iff _ _).mpr
    (Relation.EqvGen.rel _ _ ⟨newRootAtom branches kind, .top, firstSide,
      (root_serial branches kind 0).2.1, atRoot⟩)

private theorem connectedLine (line : (molecule branches kind).data.incidence.Line) :
    HardSphere.definition57ExactComponentOfLine (molecule branches kind) (rootLine branches kind) =
      HardSphere.definition57ExactComponentOfLine (molecule branches kind) line := by
  have rootOwner : (incidence branches kind).lineOfEdge (newTopEdge branches kind 0) = rootLine branches kind :=
    (edge_owner_cases branches kind 0 _ _).mpr (Or.inr ⟨rfl, rfl⟩)
  have rootComponent := (incidence branches kind).moleculeComponentOfEdge_eq_componentOfLine_of_owner
    (linePath branches kind) (rootLine branches kind) (newTopEdge branches kind 0) rootOwner
  obtain ⟨_, start, walk, _, _, _⟩ := (linePath branches kind).exists_traversal_of_bottom_not_emptyEnd line
    (edge_ne_empty branches kind _)
  obtain ⟨port, atStart, atBottom, atEdge⟩ := walk.exists_bottom_port
  have incident := incident_component branches kind start _ .bottom
    ((RawIncidence.edgeAtAtomOnSide_iff _ _ _ _).mpr ⟨port, atStart, atBottom, atEdge⟩)
  exact rootComponent.symm.trans incident

/-- All original particles lie in the actual whole molecule component of
the intrinsic unique labeled root. This includes both absent branch particles. -/
theorem connectedRoot : ∀ line : (molecule branches kind).data.incidence.Line,
    HardSphere.definition57ExactComponentOfLine (molecule branches kind)
      ((molecule branches kind).section14RootLine (uniqueRoot branches kind)) =
        HardSphere.definition57ExactComponentOfLine (molecule branches kind) line := by
  intro line
  rw [intrinsicRootLine]
  exact connectedLine branches kind line

/-- The original intrinsic root atom is exactly the newly attached root. -/
theorem intrinsicRootAtom : (molecule branches kind).section14RootAtom
    (uniqueRoot branches kind) (connectedRoot branches kind) ⟨newRootAtom branches kind⟩ = newRootAtom branches kind := by
  have atRoot := ((molecule branches kind).section14RootAtom_spec
    (uniqueRoot branches kind) (connectedRoot branches kind) ⟨newRootAtom branches kind⟩).1
  rw [intrinsicRootLine] at atRoot
  have top : ((molecule branches kind).wellFormed.lineEndWellFormed.topEndOf (rootLine branches kind)).val =
      newTopEdge branches kind 0 := topEnd_root_read branches kind 0
  rw [top] at atRoot
  exact (linePath branches kind).eq_atom_of_edgeAtAtomOnSide atRoot (root_serial branches kind 0).2.1

end
end Boltzmann.Molecule.Section14Graft
