module

public import Boltzmann.Molecule.Section14RootBoundaryTreeFamily

/-! # Definition 14.1: the prescribed root convention keeps an existing paper tree class -/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14DescendantTree
open Classical
noncomputable section

variable {n : ℕ} {M : LabeledMolecule} (tree : Section14DescendantTree n M)

local notation "B" => M.section14RootBoundary tree.uniqueRoot tree.connected tree.hasAtom

private theorem boundaryEdgeForm (edge : M.data.incidence.Edge) :
    (B).data.incidence.edgeForm edge = M.data.incidence.edgeForm edge := by
  change (if edge ∈ ({(M.wellFormed.lineEndWellFormed.topEndOf
    (M.section14RootLine tree.uniqueRoot)).val} : Finset M.data.incidence.Edge)
    then EdgeForm.nonemptyEnd .fixed else match M.data.incidence.edgeForm edge with
      | .nonemptyEnd _ => EdgeForm.nonemptyEnd .free
      | other => other) = M.data.incidence.edgeForm edge
  simp only [Finset.mem_singleton]
  by_cases root : edge = (M.wellFormed.lineEndWellFormed.topEndOf (M.section14RootLine tree.uniqueRoot)).val
  · rw [ite_eq_left root]
    exact ((tree.fixedRootEnd edge).mpr root).symm
  · rw [ite_eq_right root]
    cases form : M.data.incidence.edgeForm edge with
    | bond => rfl
    | emptyEnd => rfl
    | nonemptyEnd status =>
      cases status with
      | free => rfl
      | fixed => exact False.elim (root ((tree.fixedRootEnd edge).mp form))

/-- On the paper's actual one-fixed-root family the boundary convention
preserves the existing Definition 3.3 class by a literal identity-carrier
isomorphism. The fixed-end premise prevents any collapse of different
original end decorations. -/
def rootBoundaryIso : LabeledMoleculeIso M (B) where
  dataIso :=
    { incidenceIso :=
        { atomEquiv := Equiv.refl _
          edgeEquiv := Equiv.refl _
          portEquiv := Equiv.refl _
          lineEquiv := Equiv.refl _
          linkEquiv := Equiv.refl _
          atomKind_map := fun _ => rfl
          edgeForm_map := boundaryEdgeForm tree
          portEdge_map := fun _ => rfl
          portAtom_map := fun _ => rfl
          portSide_map := fun _ => rfl
          lineOfEdge_map := fun _ => rfl }
      bounds_eq := rfl
      atomLayer_map := fun _ => rfl
      startLayer_map := fun _ => rfl
      finishLayer_map := fun _ => rfl
      linkEnds_map := fun link => by
        exact Fin.elim0 (Fin.cast tree.noInitialLinks link.val) }
  rootLabel_map := fun _ _ => rfl

/-- Applying the paper root convention to a tree already in M*_n leaves
exactly the same original quotient summand, with multiplicity one. -/
theorem rootBoundary_class_eq :
    (Quotient.mk (representativeSetoid (Section14DescendantTree n)) ⟨M, tree⟩ : Section14DescendantTreeClass n) =
      Quotient.mk (representativeSetoid (Section14DescendantTree n))
        ⟨(B), M.section14RootBoundary_descendantTree tree.uniqueRoot tree.connected tree.hasAtom
          tree.lowerLayer tree.upperLayer tree.noInitialLinks tree.allDescendants tree.rhoZero tree.atomCount⟩ :=
  Quotient.sound ⟨tree.rootBoundaryIso⟩

end
end Boltzmann.Molecule.Section14DescendantTree
