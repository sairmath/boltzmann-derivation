module

public import Boltzmann.Molecule.Cutting.Prop1218ActualFreePairClassification

/-!
# Exact piece-bond reading through the actual free-output port map

A piece port is a bond precisely when its current segment is intact and
it sees another selected atom. Both conditions pass through the same
literal free-output maps, including after later selected deletions. Hence
the bond/end distinction used in physical goodness witnesses is unchanged.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open Classical MoleculeData.GeneralCutComponents

private theorem piece_bond_iff
    {M : RawIncidence} (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (S A : Finset M.Atom) (p : M.Port) :
    M.piecePortForm S A p = .bond ↔ M.SegmentIntact S (M.portEdge p) ∧
      ∃ a ∈ A, a ≠ M.portAtom p ∧ M.SeesAtom p a := by
  constructor
  · intro bond
    have intact := M.segmentIntact_of_piecePortForm_eq_bond bond
    refine ⟨intact, ?_⟩
    by_cases selected : M.SegmentIntact A (M.portEdge p)
    · have originalBond := (M.piecePortForm_of_inside intact selected).symm.trans bond
      obtain ⟨q, same, opposite⟩ := M.exists_other_port_of_bond path originalBond
      have onSegment : M.portAtom q ∈ M.segmentAtoms (M.portEdge p) :=
        same ▸ M.portAtom_mem_segmentAtoms q
      exact ⟨M.portAtom q, selected onSegment,
        M.portAtom_ne_of_bond_ports acyclic originalBond same opposite,
        M.seesAtom_of_bond_ports same opposite⟩
    · by_contra absent
      have free := M.piecePortForm_eq_free intact selected absent
      rw [free] at bond
      cases bond
  · rintro ⟨intact, a, member, different, sees⟩
    exact M.piecePortForm_eq_bond_of_seesAtom path intact member different sees

/-- A later native piece port is a bond exactly when its literal original
port is a bond in the same decoded piece and chronological state. -/
theorem p1218_actual_free_piece_bond_iff
    (data : MoleculeData) (wf : data.WellFormed)
    (A E : Finset data.incidence.Atom) (inside : E ⊆ A) :
    let free := generalCutOutputData data wf A true
    let atoms := generalCutOutputAtomEquiv data wf A true
    let ports := generalCutOutputPortEquiv data wf A true
    let decode := fun a : free.incidence.Atom => (atoms a).val
    let V := Finset.univ.filter (fun a => decode a ∉ E)
    ∀ (B : Finset free.incidence.Atom) (p : free.incidence.Port),
      free.incidence.piecePortForm V B p = .bond ↔
        data.incidence.piecePortForm (Finset.univ \ E) (B.image decode) (ports p).val = .bond := by
  intro free atoms ports decode V B p
  let wfFree := generalCutOutputData_wellFormed data wf A true
  have injective : Function.Injective decode := fun _ _ same => atoms.injective (Subtype.ext same)
  obtain ⟨_, owner, _, _, _⟩ := p1218_actual_output_literal_decoders data wf A true
  rw [piece_bond_iff wfFree.linePathWellFormed wfFree.parentAcyclic,
    piece_bond_iff wf.linePathWellFormed wf.parentAcyclic]
  refine and_congr (p1218_actual_free_output_segmentIntact_sdiff_iff data wf A E inside p) ?_
  constructor
  · rintro ⟨a, member, different, sees⟩
    refine ⟨decode a, Finset.mem_image.mpr ⟨a, member, rfl⟩, ?_,
      (p1218_actual_free_output_seesAtom_iff data wf A p a).mp sees⟩
    rw [owner]
    exact fun same => different (injective same)
  · rintro ⟨a, member, different, sees⟩
    obtain ⟨b, bMember, rfl⟩ := Finset.mem_image.mp member
    refine ⟨b, bMember, ?_, (p1218_actual_free_output_seesAtom_iff data wf A p b).mpr sees⟩
    intro same
    apply different
    rw [owner]
    exact congrArg decode same

end Boltzmann.Molecule.RawIncidence
