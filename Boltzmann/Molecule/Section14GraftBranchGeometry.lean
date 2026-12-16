module

public import Boltzmann.Molecule.Section14GraftBranchCarriers

/-! # Proposition 14.4: original branch endpoints and port uniqueness -/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14GraftBranch
open Classical
noncomputable section

private theorem original_ne_empty {n : ℕ} {M : LabeledMolecule}
    (tree : Section14DescendantTree n M) (edge : M.data.incidence.Edge) :
    M.data.incidence.edgeForm edge ≠ .emptyEnd := by
  let root := M.section14RootAtom tree.uniqueRoot tree.connected tree.hasAtom
  have atRoot := (M.section14RootAtom_spec tree.uniqueRoot tree.connected tree.hasAtom).1
  let incoming := (M.wellFormed.lineEndWellFormed.topEndOf (M.section14RootLine tree.uniqueRoot)).val
  let component := HardSphere.definition57ExactComponentOfLine M (M.section14RootLine tree.uniqueRoot)
  have rootComponent : M.data.incidence.moleculeComponentOfEdge incoming = component :=
    M.data.incidence.moleculeComponentOfEdge_eq_componentOfLine_of_owner M.wellFormed.linePathWellFormed _ _
      (M.wellFormed.lineEndWellFormed.lineOfEdge_topEndOf _)
  have atomMember : root ∈ M.data.incidence.moleculeComponentAtoms component :=
    (M.data.incidence.mem_moleculeComponentAtoms component root).mpr ⟨incoming, .top, rootComponent, atRoot⟩
  exact AtomBearingComponentNoEmpty.edge_ne_empty_of_atom_mem_component M.data.incidence
    M.wellFormed.linePathWellFormed.emptyEndArity component root atomMember edge
    ((M.data.incidence.moleculeComponentOfEdge_eq_componentOfLine_of_owner
      M.wellFormed.linePathWellFormed _ _ rfl).trans (tree.connected _).symm)

/-- Every graft branch edge is nonempty; the absent branch has its explicit
free input end and occupied branches have the original connected carriers. -/
theorem edgeForm_ne_empty (branch : Section14TreeBranchClass) (edge : Edge branch) :
    edgeForm branch edge ≠ .emptyEnd := by
  cases branch with
  | none => simp [edgeForm]
  | some branch =>
      obtain ⟨n, treeClass⟩ := branch
      simp only [edgeForm]
      split_ifs
      · simp
      · exact original_ne_empty treeClass.out.2 edge

/-- An original branch edge has at most one original port on each side. -/
theorem port_unique (branch : Section14TreeBranchClass) (first second : Port branch)
    (sameEdge : portEdge branch first = portEdge branch second)
    (sameSide : portSide branch first = portSide branch second) : first = second := by
  cases branch with
  | none => exact Empty.elim first
  | some branch =>
      obtain ⟨n, treeClass⟩ := branch
      exact treeClass.out.1.data.incidence.port_eq_of_portEdge_of_portSide
        treeClass.out.1.wellFormed.linePathWellFormed sameEdge sameSide rfl rfl

/-- Every original port on the incoming branch edge is a top port. The
bottom port on an entering bond is supplied only by the new root. -/
theorem root_port_top (branch : Section14TreeBranchClass) (port : Port branch)
    (incoming : portEdge branch port = rootEdge branch) : portSide branch port = .top := by
  cases branch with
  | none => exact Empty.elim port
  | some branch =>
      obtain ⟨n, treeClass⟩ := branch
      let M := treeClass.out.1
      let tree := treeClass.out.2
      have fixed := (tree.fixedRootEnd (rootEdge (some ⟨n, treeClass⟩))).mpr rfl
      have top := (M.wellFormed.lineEndWellFormed.topEndOf (M.section14RootLine tree.uniqueRoot)).2
      obtain ⟨original, ⟨member, side⟩, _⟩ :=
        (M.data.incidence.isEndOnSide_nonemptyEnd_iff_existsUnique_port
          M.wellFormed.nonemptyEndsHaveOnePort .top fixed).mp top
      have same := Finset.card_le_one.mp
        (le_of_eq (M.wellFormed.nonemptyEndsHaveOnePort _ .fixed fixed)) port
        ((M.data.incidence.mem_portsOfEdge _ port).mpr incoming) original member
      exact (congrArg M.data.incidence.portSide same).trans side

/-- Every bond in the grafted branch has its original top port. -/
theorem bond_top_port (branch : Section14TreeBranchClass) (edge : Edge branch)
    (bond : edgeForm branch edge = .bond) :
    ∃ port : Port branch, portEdge branch port = edge ∧ portSide branch port = .top := by
  cases branch with
  | none => cases bond
  | some branch =>
      obtain ⟨n, treeClass⟩ := branch
      by_cases incoming : edge = rootEdge (some ⟨n, treeClass⟩)
      · subst edge
        have fixed := (treeClass.out.2.fixedRootEnd (rootEdge (some ⟨n, treeClass⟩))).mpr rfl
        have top := (treeClass.out.1.wellFormed.lineEndWellFormed.topEndOf
          (treeClass.out.1.section14RootLine treeClass.out.2.uniqueRoot)).2
        obtain ⟨port, ⟨member, side⟩, _⟩ :=
          (treeClass.out.1.data.incidence.isEndOnSide_nonemptyEnd_iff_existsUnique_port
            treeClass.out.1.wellFormed.nonemptyEndsHaveOnePort .top fixed).mp top
        exact ⟨port, (treeClass.out.1.data.incidence.mem_portsOfEdge _ port).mp member, side⟩
      · have original : treeClass.out.1.data.incidence.edgeForm edge = .bond := by
          simpa only [edgeForm, ite_eq_right incoming] using bond
        exact ⟨treeClass.out.1.wellFormed.bondOrientation.portOnSide ⟨edge, original⟩ .top,
          treeClass.out.1.wellFormed.bondOrientation.portEdge_portOnSide ⟨edge, original⟩ .top,
          treeClass.out.1.wellFormed.bondOrientation.portSide_portOnSide ⟨edge, original⟩ .top⟩

/-- A branch bond other than the incoming edge has its original bottom port. -/
theorem bond_bottom_port (branch : Section14TreeBranchClass) (edge : Edge branch)
    (bond : edgeForm branch edge = .bond) (notIncoming : edge ≠ rootEdge branch) :
    ∃ port : Port branch, portEdge branch port = edge ∧ portSide branch port = .bottom := by
  cases branch with
  | none => cases bond
  | some branch =>
      obtain ⟨n, treeClass⟩ := branch
      have original : treeClass.out.1.data.incidence.edgeForm edge = .bond := by
        simpa only [edgeForm, ite_eq_right notIncoming] using bond
      exact ⟨treeClass.out.1.wellFormed.bondOrientation.portOnSide ⟨edge, original⟩ .bottom,
        treeClass.out.1.wellFormed.bondOrientation.portEdge_portOnSide ⟨edge, original⟩ .bottom,
        treeClass.out.1.wellFormed.bondOrientation.portSide_portOnSide ⟨edge, original⟩ .bottom⟩

/-- A retained nonincoming nonempty end has exactly its original one port. -/
theorem nonempty_port_unique (branch : Section14TreeBranchClass) (edge : Edge branch) (status : EndStatus)
    (form : edgeForm branch edge = .nonemptyEnd status) (notIncoming : edge ≠ rootEdge branch) :
    ∃! port : Port branch, portEdge branch port = edge := by
  cases branch with
  | none =>
      have equal : edge = rootEdge none := by cases edge; rfl
      exact False.elim (notIncoming equal)
  | some branch =>
      obtain ⟨n, treeClass⟩ := branch
      have original : treeClass.out.1.data.incidence.edgeForm edge = .nonemptyEnd status := by
        simpa only [edgeForm, ite_eq_right notIncoming] using form
      change ∃! port : treeClass.out.1.data.incidence.Port, treeClass.out.1.data.incidence.portEdge port = edge
      simpa only [RawIncidence.mem_portsOfEdge] using
        (Finset.card_eq_one_iff_existsUnique.mp
          (treeClass.out.1.wellFormed.nonemptyEndsHaveOnePort edge status original))

/-- If the incoming edge remains a nonempty end, its branch is absent and
there are no original ports; its one port is the new root bottom port. -/
theorem incoming_end_no_port (branch : Section14TreeBranchClass) (status : EndStatus)
    (form : edgeForm branch (rootEdge branch) = .nonemptyEnd status) : IsEmpty (Port branch) := by
  cases branch with
  | none => exact inferInstanceAs (IsEmpty Empty)
  | some branch =>
      obtain ⟨n, treeClass⟩ := branch
      simp only [edgeForm] at form
      cases form

end
end Boltzmann.Molecule.Section14GraftBranch
