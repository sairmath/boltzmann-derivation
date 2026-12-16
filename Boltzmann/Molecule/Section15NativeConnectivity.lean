module

public import Boltzmann.Molecule.Section15NativeAtomComponent

/-!
# Native connectedness implies atom ov-connectedness

Source: Definitions 3.1, 3.5 and 8.4. Connectivity is transported through
actual edge-incidence paths, not inferred from component counts. An actual
atom in the single native component first excludes isolated empty edges.
Every remaining edge has an actual incident port; the two incidences of
one edge are either at the same atom or form its actual oriented bond.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence
noncomputable section
open Classical

private theorem native_shared_edge_ovConnected (M : RawIncidence)
    (path : M.LinePathWellFormed) {edge : M.Edge} {a b : M.Atom} {left right : Side}
    (first : M.EdgeAtAtomOnSide a left edge) (second : M.EdgeAtAtomOnSide b right edge) :
    M.OvConnected a b := by
  cases left <;> cases right
  · have equal := path.eq_atom_of_edgeAtAtomOnSide first second
    subst b
    exact M.ovConnected_refl _
  · exact M.ovConnected_of_ovAdjacent
      (Or.inl (M.ovParent_of_parentVia (M.parentVia_of_edgeAtAtomOnSide path first second)))
  · exact M.ovConnected_of_ovAdjacent
      (Or.inr (M.ovParent_of_parentVia (M.parentVia_of_edgeAtAtomOnSide path second first)))
  · have equal := path.eq_atom_of_edgeAtAtomOnSide first second
    subst b
    exact M.ovConnected_refl _

/-- Genuine connectedness of the complete native edge-component carrier
implies the source ov-connectedness of the complete atom carrier. Empty
atom carriers are handled vacuously, not by choosing a fictitious atom. -/
theorem section15_native_connected_isOvConnected (M : RawIncidence)
    (path : M.LinePathWellFormed) (bottom : M.AtomsHaveTwoBottomPorts)
    (connected : Subsingleton M.MoleculeComponent) : M.IsOvConnected Finset.univ := by
  intro a _ b _
  have noEmpty := M.section15_native_connected_no_empty path bottom connected a
  have existsPort (edge : M.Edge) : ∃ port : M.Port, M.portEdge port = edge := by
    apply (M.edge_ne_emptyEnd_iff_exists_port path edge).mp
    intro empty
    have member := (M.mem_emptyEndEdges edge).mpr empty
    rw [noEmpty] at member
    exact Finset.notMem_empty edge member
  let port (edge : M.Edge) : M.Port := Classical.choose (existsPort edge)
  have portEdge (edge : M.Edge) : M.portEdge (port edge) = edge :=
    Classical.choose_spec (existsPort edge)
  have incident (edge : M.Edge) :
      M.EdgeAtAtomOnSide (M.portAtom (port edge)) (M.portSide (port edge)) edge :=
    (M.edgeAtAtomOnSide_iff _ _ _).mpr ⟨port edge, rfl, rfl, portEdge edge⟩
  have edgePath {first second : M.Edge} (route : M.SameMoleculeComponent first second) :
      M.OvConnected (M.portAtom (port first)) (M.portAtom (port second)) := by
    induction route with
    | rel first second adjacent =>
        obtain ⟨atom, firstSide, secondSide, hfirst, hsecond⟩ := adjacent
        exact M.ovConnected_trans
          (native_shared_edge_ovConnected M path (incident first) hfirst)
          (native_shared_edge_ovConnected M path hsecond (incident second))
    | refl => exact M.ovConnected_refl _
    | symm _ _ _ ih => exact M.ovConnected_symm ih
    | trans _ _ _ _ _ left right => exact M.ovConnected_trans left right
  obtain ⟨pa, hpa⟩ := Finset.card_pos.mp
    (show 0 < (M.bottomPortsAt a).card by rw [M.card_bottomPortsAt bottom]; omega)
  obtain ⟨pb, hpb⟩ := Finset.card_pos.mp
    (show 0 < (M.bottomPortsAt b).card by rw [M.card_bottomPortsAt bottom]; omega)
  have ia : M.EdgeAtAtomOnSide a .bottom (M.portEdge pa) :=
    (M.edgeAtAtomOnSide_iff _ _ _).mpr
      ⟨pa, (M.mem_bottomPortsAt a pa).mp hpa |>.1, (M.mem_bottomPortsAt a pa).mp hpa |>.2, rfl⟩
  have ib : M.EdgeAtAtomOnSide b .bottom (M.portEdge pb) :=
    (M.edgeAtAtomOnSide_iff _ _ _).mpr
      ⟨pb, (M.mem_bottomPortsAt b pb).mp hpb |>.1, (M.mem_bottomPortsAt b pb).mp hpb |>.2, rfl⟩
  have route := (M.moleculeComponentOfEdge_eq_iff _ _).mp
    (connected.elim (M.moleculeComponentOfEdge (M.portEdge pa))
      (M.moleculeComponentOfEdge (M.portEdge pb)))
  exact M.ovConnected_trans
    (native_shared_edge_ovConnected M path ia (incident _))
    (M.ovConnected_trans (edgePath route)
      (native_shared_edge_ovConnected M path (incident _) ib))

end
end Boltzmann.Molecule.RawIncidence
