module

public import Boltzmann.Estimates.Prop1217ActualFreeSingletonShapes

/-!
# Lift original piece bonds into the same actual free branch

The actual endpoint-exact free output preserves intactness and visibility
through its literal original atom and port readers. Both bond witnesses
are constructed from their original ports, including later deletions.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents GeneralCutOutputRegular
open OvSegment OvSegment.GeneralCutLinePath OvSegment.AffectedSegmentPorts

/-- Original and actual piece bonds have the same literal atom witnesses.
This uses only intact live segments, not an O fixed/free-form identity. -/
theorem q1217_actual_free_piece_bond_iff
    (data : MoleculeData) (wf : data.WellFormed)
    (A D : Finset data.incidence.Atom) (inside : D ⊆ A) :
    let M := data.incidence
    let F := generalCutOutputData data wf A true
    let atoms := generalCutOutputAtomEquiv data wf A true
    let decode := fun a : F.incidence.Atom => (atoms a).val
    let V := Finset.univ.filter (fun a => decode a ∉ D)
    ∀ (B : Finset F.incidence.Atom) (m n : F.incidence.Atom), m ∈ B → n ∈ B → m ≠ n →
      (F.incidence.PieceBondBetween V B m n ↔
        M.PieceBondBetween (Finset.univ \ D) (B.image decode) (decode m) (decode n)) := by
  intro M F atoms decode V B m n mMember nMember different
  constructor
  · rintro ⟨p, q, pOwner, qOwner, pBond, qBond, pSees, qSees⟩
    let ports := generalCutOutputPortEquiv data wf A true
    obtain ⟨_, owners, _, _, _⟩ := p1218_actual_output_literal_decoders data wf A true
    refine ⟨(ports p).val, (ports q).val,
      (owners p).trans (congrArg decode pOwner), (owners q).trans (congrArg decode qOwner),
      (p1218_actual_free_piece_bond_iff data wf A D inside B p).mp pBond,
      (p1218_actual_free_piece_bond_iff data wf A D inside B q).mp qBond,
      (p1218_actual_free_output_seesAtom_iff data wf A p n).mp pSees,
      (p1218_actual_free_output_seesAtom_iff data wf A q m).mp qSees⟩
  · rintro ⟨p, q, pOwner, qOwner, pBond, qBond, pSees, qSees⟩
    let ports := generalCutOutputPortEquiv data wf A true
    obtain ⟨_, owners, _, _, _⟩ := p1218_actual_output_literal_decoders data wf A true
    have injective : Function.Injective decode := fun _ _ h => atoms.injective (Subtype.ext h)
    have lift (r : M.Port) (a : F.incidence.Atom) (owner : M.portAtom r = decode a) :
        ∃ s : F.incidence.Port, (ports s).val = r ∧ F.incidence.portAtom s = a := by
      have selected : decide (M.portAtom r ∈ A) = true := by rw [owner]; exact (atoms a).property
      let s := ports.symm ⟨r, selected⟩
      have decoded : (ports s).val = r := congrArg Subtype.val (ports.apply_symm_apply _)
      refine ⟨s, decoded, injective ?_⟩
      exact (owners s).symm.trans ((congrArg M.portAtom decoded).trans owner)
    obtain ⟨p', pDecoded, pOwner'⟩ := lift p m pOwner
    obtain ⟨q', qDecoded, qOwner'⟩ := lift q n qOwner
    have pLive : F.incidence.SegmentIntact V (F.incidence.portEdge p') ∧ F.incidence.SeesAtom p' n := by
      constructor
      · apply (p1218_actual_free_output_segmentIntact_sdiff_iff data wf A D inside p').mpr
        change M.SegmentIntact (Finset.univ \ D) (M.portEdge (ports p').val)
        rw [pDecoded]
        exact M.segmentIntact_of_piecePortForm_eq_bond pBond
      · apply (p1218_actual_free_output_seesAtom_iff data wf A p' n).mpr
        change M.SeesAtom (ports p').val (decode n)
        rwa [pDecoded]
    have qLive : F.incidence.SegmentIntact V (F.incidence.portEdge q') ∧ F.incidence.SeesAtom q' m := by
      constructor
      · apply (p1218_actual_free_output_segmentIntact_sdiff_iff data wf A D inside q').mpr
        change M.SegmentIntact (Finset.univ \ D) (M.portEdge (ports q').val)
        rw [qDecoded]
        exact M.segmentIntact_of_piecePortForm_eq_bond qBond
      · apply (p1218_actual_free_output_seesAtom_iff data wf A q' m).mpr
        change M.SeesAtom (ports q').val (decode m)
        rwa [qDecoded]
    refine ⟨p', q', pOwner', qOwner', ?_, ?_, pLive.2, qLive.2⟩
    · exact F.incidence.piecePortForm_eq_bond_of_seesAtom
        (generalCutOutputData_wellFormed data wf A true).linePathWellFormed pLive.1
        nMember (by rw [pOwner']; exact Ne.symm different) pLive.2
    · exact F.incidence.piecePortForm_eq_bond_of_seesAtom
        (generalCutOutputData_wellFormed data wf A true).linePathWellFormed qLive.1
        mMember (by rw [qOwner']; exact different) qLive.2

end Boltzmann.HardSphere
