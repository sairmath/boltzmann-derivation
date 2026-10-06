module

public import Boltzmann.Molecule.Section14Twist
public import Boltzmann.Molecule.Definition73TopOutputInsertion

/-!
# Proposition 14.2: the selected atom has two actual free top ends

The boundary assumptions are exactly the part of Definition 14.1 used on
printed page 170: the unique fixed edge is incident to the root atom. A
highest atom outside its descendants has no parents. The original edge
arity and orientation then force both its top edges to be nonempty free
ends. In particular they belong to the actual integrated carrier E_*;
no fullness assumption is imposed on this one-root molecule.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

/-- A top edge of a parentless atom is a nonempty end, using the actual
oriented-bond and empty-end arity certificates. -/
theorem section14_topEdge_is_nonemptyEnd_of_no_parent
    (M : RawIncidence) (path : M.LinePathWellFormed) (current : M.Atom)
    (noParent : ∀ parent : M.Atom, ¬ M.Parent parent current)
    (port : M.Port) (htop : port ∈ M.topPortsAt current) :
    ∃ status : EndStatus, M.edgeForm (M.portEdge port) = .nonemptyEnd status := by
  have topIncidence : M.EdgeAtAtomOnSide current .top (M.portEdge port) :=
    ⟨port, htop, rfl⟩
  cases form : M.edgeForm (M.portEdge port) with
  | bond =>
      let bond : M.BondEdge := ⟨M.portEdge port, form⟩
      let bottom := path.bondOrientation.portOnSide bond .bottom
      have side : M.portSide bottom = .bottom :=
        path.bondOrientation.portSide_portOnSide bond .bottom
      have edge : M.portEdge bottom = M.portEdge port :=
        path.bondOrientation.portEdge_portOnSide bond .bottom
      exact False.elim (noParent (M.portAtom bottom)
        ⟨M.portEdge port, form,
          (M.edgeAtAtomOnSide_iff _ _ _).mpr ⟨bottom, rfl, side, edge⟩,
          topIncidence⟩)
  | nonemptyEnd status => exact ⟨status, rfl⟩
  | emptyEnd =>
      have empty := M.portsOfEdge_eq_empty_of_emptyEnd path.emptyEndArity form
      have member : port ∈ M.portsOfEdge (M.portEdge port) := by simp
      rw [empty] at member
      exact False.elim (Finset.notMem_empty _ member)

/-- With the unique fixed end at the root atom, every top port of the
selected highest outsider has a free edge. The edge identities are retained. -/
theorem section14_highest_outside_topEdge_free
    (M : RawIncidence) (path : M.LinePathWellFormed)
    (root current : M.Atom)
    (highest : M.IsHighestIn (M.atomFinset \ M.descendantsOf root) current)
    (rootPort : M.Port) (rootPort_mem : rootPort ∈ M.topPortsAt root)
    (uniqueFixed : ∀ edge : M.Edge, M.edgeForm edge = .nonemptyEnd .fixed →
      edge = M.portEdge rootPort)
    (port : M.Port) (htop : port ∈ M.topPortsAt current) :
    M.edgeForm (M.portEdge port) = .nonemptyEnd .free := by
  have selected := M.section14_highest_outside_has_no_parent root current highest
  obtain ⟨status, form⟩ :=
    M.section14_topEdge_is_nonemptyEnd_of_no_parent path current selected.2 port htop
  cases status with
  | free => exact form
  | fixed =>
      have sameEdge := uniqueFixed (M.portEdge port) form
      obtain ⟨one, _, unique⟩ := Finset.card_eq_one_iff_existsUnique.mp
        (path.nonemptyEndArity (M.portEdge port) .fixed form)
      have portOne : port = one := unique port (by simp)
      have rootOne : rootPort = one := unique rootPort (by simp [sameEdge])
      have sameAtom : current = root := by
        calc
          current = M.portAtom port := ((M.mem_topPortsAt _ _).mp htop).1.symm
          _ = M.portAtom rootPort := congrArg M.portAtom (portOne.trans rootOne.symm)
          _ = root := ((M.mem_topPortsAt _ _).mp rootPort_mem).1
      apply False.elim
      apply selected.1
      exact sameAtom ▸ M.self_mem_descendantsOf root

/-- Both actual output edges of the Proposition 14.2 atom are integrated,
even though the molecule itself retains its fixed root end. -/
theorem section14_highest_outside_topEdgesIntegrated
    (M : RawIncidence) (path : M.LinePathWellFormed)
    (root current : M.Atom)
    (highest : M.IsHighestIn (M.atomFinset \ M.descendantsOf root) current)
    (rootPort : M.Port) (rootPort_mem : rootPort ∈ M.topPortsAt root)
    (uniqueFixed : ∀ edge : M.Edge, M.edgeForm edge = .nonemptyEnd .fixed →
      edge = M.portEdge rootPort)
    (presentation : M.Definition73AtomBranchPresentation current) :
    presentation.Definition73TopEdgesIntegrated := by
  have free : ∀ port ∈ M.topPortsAt current, M.portEdge port ∈ M.starEdges := by
    intro port hport
    have form := M.section14_highest_outside_topEdge_free path root current highest
      rootPort rootPort_mem uniqueFixed port hport
    simp [starEdges, freeEndEdges, freeNonemptyEndEdges, form]
  exact ⟨free presentation.topFirst presentation.topFirst_mem,
    free presentation.topSecond presentation.topSecond_mem⟩

end Boltzmann.Molecule.RawIncidence
