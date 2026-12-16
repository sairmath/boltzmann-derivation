module

public import Boltzmann.Molecule.Cutting.Prop1218ActualFreePieceBond

/-!
# All three incident piece forms retain their literal original meaning

The same free-output port has exactly the same bond, free-end or fixed-end
form in a later decoded piece. The bond law and the fixed-port state law
are combined using the fact that an incident port cannot carry an empty
end. Original parent acyclicity also preserves distinct edges at a single
atom. These are structural readers, independent of any phase assignment.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open Classical MoleculeData.GeneralCutComponents GeneralCutOutputRegular

private theorem piece_fixed_iff {M : RawIncidence}
    (path : M.LinePathWellFormed) (regular : M.IsRegular)
    (S B : Finset M.Atom) (p : M.Port) (member : M.portAtom p ∈ B) :
    M.piecePortForm S B p = .nonemptyEnd .fixed ↔
      M.portForm S p = .nonemptyEnd .fixed := by
  have same : p ∈ M.fixedPiecePortsAt S B (M.portAtom p) ↔
      p ∈ M.fixedPortsIn S (M.portAtom p) := by
    rw [M.fixedPiecePortsAt_eq path regular member]
  simpa only [M.mem_fixedPiecePortsAt, M.mem_fixedPortsIn, true_and] using same

private theorem piece_not_empty {M : RawIncidence}
    (path : M.LinePathWellFormed) (S B : Finset M.Atom) (p : M.Port) :
    M.piecePortForm S B p ≠ .emptyEnd := by
  have original : M.edgeForm (M.portEdge p) ≠ .emptyEnd := by
    intro empty
    have zero := path.emptyEndArity _ empty
    have present : p ∈ M.portsOfEdge (M.portEdge p) := by simp [portsOfEdge]
    exact (Finset.card_ne_zero.mpr ⟨p, present⟩) zero
  unfold piecePortForm portForm
  split_ifs <;> simp_all

private theorem edgeForm_eq_of_incident_predicates (first second : EdgeForm)
    (firstNonempty : first ≠ .emptyEnd) (secondNonempty : second ≠ .emptyEnd)
    (bond : first = .bond ↔ second = .bond)
    (fixed : first = .nonemptyEnd .fixed ↔ second = .nonemptyEnd .fixed) : first = second := by
  cases first <;> cases second <;> simp_all
  rename_i s t
  cases s <;> cases t <;> simp_all

/-- Every actual free-piece port at a selected atom retains its complete
original piece form, including free and fixed end status after deletions. -/
theorem p1218_actual_free_piece_portForm
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    (A E : Finset data.incidence.Atom) (inside : E ⊆ A) :
    let free := generalCutOutputData data wf A true
    let atoms := generalCutOutputAtomEquiv data wf A true
    let ports := generalCutOutputPortEquiv data wf A true
    let decode := fun a : free.incidence.Atom => (atoms a).val
    let V := Finset.univ.filter (fun a => decode a ∉ E)
    ∀ (B : Finset free.incidence.Atom) (p : free.incidence.Port),
      free.incidence.portAtom p ∈ B →
      free.incidence.piecePortForm V B p =
        data.incidence.piecePortForm (Finset.univ \ E) (B.image decode) (ports p).val := by
  intro free atoms ports decode V B p member
  let nativeWf := generalCutOutputData_wellFormed data wf A true
  have nativeRegular := generalCutOutputData_isRegular data wf A regular true
  obtain ⟨_, owner, _, _, _⟩ := p1218_actual_output_literal_decoders data wf A true
  have originalMember : data.incidence.portAtom (ports p).val ∈ B.image decode := by
    rw [owner]
    exact Finset.mem_image.mpr ⟨free.incidence.portAtom p, member, rfl⟩
  apply edgeForm_eq_of_incident_predicates
  · exact piece_not_empty nativeWf.linePathWellFormed V B p
  · exact piece_not_empty wf.linePathWellFormed _ _ _
  · exact p1218_actual_free_piece_bond_iff data wf A E inside B p
  · rw [piece_fixed_iff nativeWf.linePathWellFormed nativeRegular V B p member,
      piece_fixed_iff wf.linePathWellFormed regular _ _ _ originalMember]
    exact p1218_actual_free_output_fixed_sdiff_iff data wf A E inside p

/-- Two distinct native edges at the same atom remain distinct original
edges, using the same literal ports and original acyclicity. -/
theorem p1218_actual_free_port_edges_distinct
    (data : MoleculeData) (wf : data.WellFormed) (A : Finset data.incidence.Atom) :
    let free := generalCutOutputData data wf A true
    let ports := generalCutOutputPortEquiv data wf A true
    ∀ p q : free.incidence.Port, free.incidence.portAtom p = free.incidence.portAtom q →
      free.incidence.portEdge p ≠ free.incidence.portEdge q →
      data.incidence.portEdge (ports p).val ≠ data.incidence.portEdge (ports q).val := by
  intro free ports p q sameAtom different sameEdge
  obtain ⟨_, owner, _, _, _⟩ := p1218_actual_output_literal_decoders data wf A true
  have sameOriginalAtom : data.incidence.portAtom (ports q).val =
      data.incidence.portAtom (ports p).val := by
    rw [owner, owner, sameAtom]
  have samePort := data.incidence.portEdge_injOn_portsAtAtom
    wf.linePathWellFormed wf.parentAcyclic (data.incidence.portAtom (ports p).val)
    ((data.incidence.mem_portsAtAtom _ _).mpr rfl)
    ((data.incidence.mem_portsAtAtom _ _).mpr sameOriginalAtom) sameEdge
  exact different (congrArg free.incidence.portEdge (ports.injective (Subtype.ext samePort)))

end Boltzmann.Molecule.RawIncidence
