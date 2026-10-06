module

public import Boltzmann.Molecule.Cutting.Prop1218StageThreeSelectedCutState
public import Boltzmann.Molecule.Cutting.SegmentLinear

/-!
# C fixed ends in the actual current-state cut

Cutting the complement of S as free leaves S on the fixed side of the
constructed general-cut incidence. Its genuine bond components do not
cross that selection boundary, so every new segment incident to S stays
inside S. At a retained C port the actual fixed status agrees with the
original current-state reading.

For affected bond ports, the constructed fixed copy has the same original
atom, side and line as the C port. Nonbond C ports instead have singleton
segments. No regularity, valence or O-port orientation comparison is used.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open OvSegment OvSegment.AffectedSegmentPorts OvSegment.GeneralCutRaw
open OvSegment.GeneralCutLinePath OvSegment.GeneralCutSelection
open OvSegment.OriginalPortBridge OvSegment.OriginalCutIncidence
open OvSegment.OriginalCutArity Definition812OrderedCut

variable {M : RawIncidence}

private theorem currentCut_c_nonbond_segmentIntact
    (hpath : M.LinePathWellFormed) (S : Finset M.Atom) {p : M.Port}
    (hp : M.portAtom p ∈ S) (hC : M.atomKind (M.portAtom p) = .C)
    (nonbond : M.edgeForm (M.portEdge p) ≠ .bond) :
    M.SegmentIntact S (M.portEdge p) := by
  classical
  cases form : M.edgeForm (M.portEdge p) with
  | bond => exact False.elim (nonbond form)
  | emptyEnd =>
      have member : p ∈ M.portsOfEdge (M.portEdge p) :=
        (M.mem_portsOfEdge _ _).mpr rfl
      have positive := Finset.card_pos.mpr ⟨p, member⟩
      have empty := hpath.emptyEndArity _ form
      omega
  | nonemptyEnd status =>
      have localIncidence : ∀ (o : M.Atom) (side : Side),
          M.EdgeAtAtomOnSide o side (M.portEdge p) →
          o = M.portAtom p ∧ side = M.portSide p :=
        fun _ _ h => M.eq_of_edgeAtAtomOnSide_nonemptyEnd hpath form rfl h
      have singleton : ∀ g : M.Edge,
          M.SameMaximalOvSegment (M.portEdge p) g → g = M.portEdge p := by
        intro g same
        induction same with
        | refl => rfl
        | tail _ step ih =>
            rename_i b c _
            subst ih
            exfalso
            rcases step with ⟨o, kind, serial⟩ | ⟨o, kind, serial⟩
            · have equal := (localIncidence _ _ serial.1).1
              rw [← equal, kind] at hC
              exact AtomKind.noConfusion hC
            · have equal := (localIncidence _ _ serial.2.1).1
              rw [← equal, kind] at hC
              exact AtomKind.noConfusion hC
      intro a member
      obtain ⟨q, atom, same⟩ := (M.mem_segmentAtoms _ _).mp member
      have edge : M.portEdge q = M.portEdge p := singleton _ same
      have equal : q = p := M.nonemptyEnd_unique_port hpath form edge rfl
      rw [equal] at atom
      exact atom ▸ hp

private theorem currentCut_unselected_c_bond_fixed
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (segment : M.OvSegment) (hmax : segment.IsMaximal)
    (nonemptyAtoms : (M.segmentAtoms segment.firstEdge).Nonempty)
    (selection : Finset M.Atom)
    (selected : (selection ∩ M.segmentAtoms segment.firstEdge).Nonempty)
    (port : OriginalBondPort segment)
    (hC : M.atomKind (M.portAtom port.val) = .C)
    (unselected : M.portAtom port.val ∉ selection) :
    originalBondCutEdgeForm hpath hacyclic segment hmax nonemptyAtoms selection selected
      (originalBondCutPortEdge hpath hacyclic segment hmax nonemptyAtoms
        selection selected port) = .nonemptyEnd .fixed := by
  classical
  let coordinates := orderedOriginalBondPortEquiv hpath segment
  let ordered := coordinates.symm port
  let indices := originalSelectedIndices hpath hacyclic segment hmax nonemptyAtoms selection
  have hasSelected : indices.Nonempty :=
    originalSelectedIndices_nonempty hpath hacyclic segment hmax nonemptyAtoms selection selected
  have outside : ordered.val.1 ∉ indices := by
    intro member
    have chosen := (mem_originalSelectedIndices
      hpath hacyclic segment hmax nonemptyAtoms selection _).mp member
    have owner : (atomBondCountIndexEquiv hpath hacyclic segment hmax nonemptyAtoms
        ordered.val.1).val = M.portAtom port.val :=
      orderedOriginalBondPortEquiv_symm_atom hpath hacyclic segment hmax nonemptyAtoms port
    rw [owner] at chosen
    exact unselected chosen
  let fixed : Incidence.FixedCopy indices := ⟨ordered.val.1, outside⟩
  let copy := coordinates (Incidence.fixedCopyPort indices hasSelected fixed)
  have fixedOwner : (Incidence.fixedCopyPort indices hasSelected fixed).val.1 =
      ordered.val.1 := (EdgeFormData.fixedCopy_orientation indices hasSelected fixed).2.2.1
  have sameAtom : M.portAtom copy.val = M.portAtom port.val := by
    change M.portAtom (orderedOriginalBondPortEquiv hpath segment
      (Incidence.fixedCopyPort indices hasSelected fixed)).val = _
    rw [orderedOriginalBondPortEquiv_atom hpath hacyclic segment hmax nonemptyAtoms,
      fixedOwner]
    exact orderedOriginalBondPortEquiv_symm_atom
      hpath hacyclic segment hmax nonemptyAtoms port
  have inSegment (r : OriginalBondPort segment) : M.portEdge r.val ∈ segment.edges := by
    obtain ⟨bond, edge⟩ := r.property
    rw [edge]
    exact (OvSegment.mem_bondsInSegment segment bond.val).mp bond.property
  have sameSegment : M.SameMaximalOvSegment (M.portEdge copy.val) (M.portEdge port.val) :=
    (M.sameMaximalOvSegment_symm
      (segment.sameMaximalOvSegment_firstEdge_of_mem (inSegment copy))).trans
      (segment.sameMaximalOvSegment_firstEdge_of_mem (inSegment port))
  have sameSide : M.portSide copy.val = M.portSide port.val := by
    cases originalSide : M.portSide port.val with
    | bottom =>
        cases copySide : M.portSide copy.val with
        | bottom => rfl
        | top =>
            exact False.elim (M.not_both_sides_on_segment_of_cAtom hpath hacyclic
              sameAtom.symm hC originalSide copySide (M.sameMaximalOvSegment_symm sameSegment))
    | top =>
        cases copySide : M.portSide copy.val with
        | bottom =>
            have copyKind : M.atomKind (M.portAtom copy.val) = .C := by
              rw [sameAtom]
              exact hC
            exact False.elim (M.not_both_sides_on_segment_of_cAtom hpath hacyclic
              sameAtom copyKind copySide originalSide sameSegment)
        | top => rfl
  have samePort : copy = port := Subtype.ext
    (M.port_eq_of_same_atom_side_line hpath hacyclic sameAtom sameSide
      (M.lineOfEdge_eq_of_sameMaximalOvSegment sameSegment))
  have incident : originalBondCutPortEdge hpath hacyclic segment hmax nonemptyAtoms
      selection selected port = Sum.inr fixed :=
    (originalBondCutPortEdge_eq_fixed_iff hpath hacyclic segment hmax nonemptyAtoms
      selection selected fixed port).mpr samePort.symm
  rw [incident]
  rfl

/-- Every actual new segment incident to the fixed remainder lies within
that remainder. This uses the negative side of selection preservation. -/
theorem p1218_currentCut_segmentIntact_on_remainder
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (S : Finset M.Atom) {p : M.Port} (hp : M.portAtom p ∈ S) :
    let N0 := generalCutIncidence hpath hacyclic Sᶜ
    N0.SegmentIntact S (N0.portEdge p) := by
  classical
  let N0 := generalCutIncidence hpath hacyclic Sᶜ
  have path : N0.LinePathWellFormed :=
    generalCutIncidence_linePathWellFormed hpath hacyclic Sᶜ
  change N0.segmentAtoms (N0.portEdge p) ⊆ S
  intro a member
  have connected := N0.sat_segmentAtoms_sameBondComponent
    path.bondOrientation path.nonemptyEndArity path.emptyEndArity
    (S := Finset.univ) (fun _ _ => Finset.mem_univ _)
    (N0.portAtom_mem_segmentAtoms p) member
  have same := generalCutIncidence_sameBondComponentWithin_selection_iff
    hpath hacyclic Sᶜ Finset.univ
    ⟨N0.portAtom p, Finset.mem_univ _⟩ ⟨a, Finset.mem_univ _⟩ connected
  by_contra absent
  exact (Finset.mem_compl.mp (same.mpr (Finset.mem_compl.mpr absent))) hp

/-- A retained C port is fixed in the actual complement cut exactly when
it is fixed in the original current-state reading, with its side unchanged. -/
theorem p1218_currentCut_cPort_fixed_iff
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (S : Finset M.Atom) {p : M.Port} (hp : M.portAtom p ∈ S)
    (hC : M.atomKind (M.portAtom p) = .C) :
    let N0 := generalCutIncidence hpath hacyclic Sᶜ
    N0.portForm S p = .nonemptyEnd .fixed ↔ M.portForm S p = .nonemptyEnd .fixed := by
  classical
  let N0 := generalCutIncidence hpath hacyclic Sᶜ
  have newForm : N0.portForm S p = N0.edgeForm (N0.portEdge p) :=
    N0.portForm_of_intact (p1218_currentCut_segmentIntact_on_remainder hpath hacyclic S hp)
  change N0.portForm S p = _ ↔ _
  rw [newForm]
  let segment := canonicalOriginalSegment hpath (M.maximalOvSegmentOf (M.portEdge p))
  have edgeMember : M.portEdge p ∈ segment.edges := by
    apply List.mem_toFinset.mp
    rw [canonicalOriginalSegment_edges]
    exact M.mem_maximalOvSegmentOf (M.portEdge p)
  have sameSegment : M.SameMaximalOvSegment segment.firstEdge (M.portEdge p) :=
    segment.sameMaximalOvSegment_firstEdge_of_mem edgeMember
  have portMember : M.portAtom p ∈ M.segmentAtoms segment.firstEdge := by
    rw [M.segmentAtoms_congr sameSegment]
    exact M.portAtom_mem_segmentAtoms p
  by_cases intact : M.SegmentIntact S (M.portEdge p)
  · have unchanged : ¬ OriginalPortAffected hpath Sᶜ p := by
      intro affected
      obtain ⟨a, onSegment, removed⟩ := affected.2.1
      have alive : a ∈ S := intact (by
        change a ∈ M.segmentAtoms segment.firstEdge at onSegment
        rwa [M.segmentAtoms_congr sameSegment] at onSegment)
      exact (Finset.mem_compl.mp removed) alive
    change (generalCutRaw hpath hacyclic Sᶜ).edgeForm
      ((generalCutRaw hpath hacyclic Sᶜ).portEdge p) = _ ↔ _
    rw [generalCutRaw_portEdge_untouched hpath hacyclic Sᶜ p unchanged,
      generalCutRaw_untouched_edgeForm, M.portForm_of_intact intact]
  · have bond : M.edgeForm (M.portEdge p) = .bond := by
      by_contra nonbond
      exact intact (currentCut_c_nonbond_segmentIntact hpath S hp hC nonbond)
    have affected : OriginalPortAffected hpath Sᶜ p := by
      refine ⟨bond, ?_, M.portAtom p, portMember, ?_⟩
      · obtain ⟨a, member, absent⟩ := M.exists_removed_atom_of_not_segmentIntact intact
        refine ⟨a, ?_, Finset.mem_compl.mpr absent⟩
        change a ∈ M.segmentAtoms segment.firstEdge
        rwa [M.segmentAtoms_congr sameSegment]
      · exact fun removed => (Finset.mem_compl.mp removed) hp
    let edgeClass : AffectedOriginalClass hpath Sᶜ :=
      ⟨M.maximalOvSegmentOf (M.portEdge p), affected.2⟩
    let localPort := affectedPortInCanonicalSegment hpath Sᶜ p affected
    have fixed : N0.edgeForm (N0.portEdge p) = .nonemptyEnd .fixed := by
      change (generalCutRaw hpath hacyclic Sᶜ).edgeForm
        ((generalCutRaw hpath hacyclic Sᶜ).portEdge localPort.val) = _
      rw [generalCutRaw_portEdge_affected hpath hacyclic Sᶜ ⟨edgeClass, localPort⟩,
        generalCutRaw_edgeForm_named]
      exact currentCut_unselected_c_bond_fixed hpath hacyclic
        (canonicalOriginalSegment hpath edgeClass.val)
        (canonicalOriginalSegment_isMaximal hpath edgeClass.val)
        (affectedClass_atoms_nonempty hpath Sᶜ edgeClass) Sᶜ
        (affectedClass_selected_nonempty hpath Sᶜ edgeClass) localPort hC
        (fun removed => (Finset.mem_compl.mp removed) hp)
    rw [fixed, M.portForm_of_broken_cAtom intact hC]

end Boltzmann.Molecule.RawIncidence
