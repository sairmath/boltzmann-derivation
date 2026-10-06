module

public import Boltzmann.Estimates.Prop1217ActualFixedSingletonShapes

/-!
# Lift original live bonds into the same actual fixed branch

An original segment intact after the specified later deletion was already
unaffected by the initial complement cut. Its actual segment carrier and
visibility therefore agree literally. This gives the reverse bond bridge
needed to construct paired pieces, without equating all O port forms.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents GeneralCutOutputRegular
open OvSegment OvSegment.GeneralCutLinePath OvSegment.AffectedSegmentPorts

/-- Intact visibility is equivalent under the literal actual fixed-output
readers after the same original deletions. -/
theorem q1217_actual_fixed_live_geometry
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    (S D : Finset data.incidence.Atom) :
    let M := data.incidence
    let F := generalCutOutputData data wf Sᶜ false
    let atoms := generalCutOutputAtomEquiv data wf Sᶜ false
    let ports := generalCutOutputPortEquiv data wf Sᶜ false
    let V := Finset.univ.filter (fun a : F.incidence.Atom => (atoms a).val ∉ D)
    ∀ (p : F.incidence.Port) (a : F.incidence.Atom),
      (F.incidence.SegmentIntact V (F.incidence.portEdge p) ∧ F.incidence.SeesAtom p a) ↔
        (M.SegmentIntact (S \ D) (M.portEdge (ports p).val) ∧ M.SeesAtom (ports p).val (atoms a).val) := by
  intro M F atoms ports V p a
  constructor
  · rintro ⟨intact, sees⟩
    exact p1218_actual_fixed_live_seesAtom data wf regular S D p a intact sees
  · rintro ⟨intact, sees⟩
    have initialIntact : M.SegmentIntact S (M.portEdge (ports p).val) :=
      intact.mono Finset.sdiff_subset
    refine ⟨?_, (p1218_stageFour_fixed_state_intact_sees_iff data wf S p a initialIntact).mpr sees⟩
    have state : V = Finset.univ.filter (fun b : F.incidence.Atom => (atoms b).val ∈ S \ D) := by
      ext b
      have retained : (atoms b).val ∈ S := by simpa using (atoms b).property
      simp only [V, Finset.mem_filter, Finset.mem_univ, Finset.mem_sdiff, retained, true_and]
    rw [state, p1218_actual_output_state_segmentIntact data wf Sᶜ (S \ D) false]
    let N := generalCutIncidence wf.linePathWellFormed wf.parentAcyclic Sᶜ
    have unaffected : ¬ OriginalClassAffected wf.linePathWellFormed Sᶜ
        (M.maximalOvSegmentOf (M.portEdge (ports p).val)) := by
      intro affected
      obtain ⟨b, member, outside⟩ :=
        ((ActualNestedConsumedMask.affected_iff wf.linePathWellFormed Sᶜ
          (M.portEdge (ports p).val)).mp affected).1
      exact (Finset.mem_compl.mp outside) (initialIntact member)
    have carrier : N.segmentAtoms (N.portEdge (ports p).val) =
        M.segmentAtoms (M.portEdge (ports p).val) :=
      ActualNestedConsumedMask.cut_segmentAtoms wf.linePathWellFormed wf.parentAcyclic Sᶜ
        (ports p).val unaffected
    change N.segmentAtoms (N.portEdge (ports p).val) ⊆ S \ D
    rw [carrier]
    exact intact

/-- Original and actual piece bonds have the same literal atom witnesses.
This uses only intact live segments, not an O fixed/free-form identity. -/
theorem q1217_actual_fixed_piece_bond_iff
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    (S D : Finset data.incidence.Atom) :
    let M := data.incidence
    let F := generalCutOutputData data wf Sᶜ false
    let atoms := generalCutOutputAtomEquiv data wf Sᶜ false
    let decode := fun a : F.incidence.Atom => (atoms a).val
    let V := Finset.univ.filter (fun a => decode a ∉ D)
    ∀ (B : Finset F.incidence.Atom) (m n : F.incidence.Atom), m ∈ B → n ∈ B → m ≠ n →
      (F.incidence.PieceBondBetween V B m n ↔
        M.PieceBondBetween (S \ D) (B.image decode) (decode m) (decode n)) := by
  intro M F atoms decode V B m n mMember nMember different
  constructor
  · exact p1218_actual_fixed_piece_bond data wf regular S D B m n mMember nMember different
  · rintro ⟨p, q, pOwner, qOwner, pBond, qBond, pSees, qSees⟩
    let ports := generalCutOutputPortEquiv data wf Sᶜ false
    obtain ⟨_, owners, _, _, _⟩ := p1218_actual_output_literal_decoders data wf Sᶜ false
    have injective : Function.Injective decode := fun _ _ h => atoms.injective (Subtype.ext h)
    have lift (r : M.Port) (a : F.incidence.Atom) (owner : M.portAtom r = decode a) :
        ∃ s : F.incidence.Port, (ports s).val = r ∧ F.incidence.portAtom s = a := by
      have selected : decide (M.portAtom r ∈ Sᶜ) = false := by rw [owner]; exact (atoms a).property
      let s := ports.symm ⟨r, selected⟩
      have decoded : (ports s).val = r := congrArg Subtype.val (ports.apply_symm_apply _)
      refine ⟨s, decoded, injective ?_⟩
      exact (owners s).symm.trans ((congrArg M.portAtom decoded).trans owner)
    obtain ⟨p', pDecoded, pOwner'⟩ := lift p m pOwner
    obtain ⟨q', qDecoded, qOwner'⟩ := lift q n qOwner
    have pLive : F.incidence.SegmentIntact V (F.incidence.portEdge p') ∧ F.incidence.SeesAtom p' n := by
      apply (q1217_actual_fixed_live_geometry data wf regular S D p' n).mpr
      change M.SegmentIntact (S \ D) (M.portEdge (ports p').val) ∧ M.SeesAtom (ports p').val (decode n)
      rw [pDecoded]
      exact ⟨M.segmentIntact_of_piecePortForm_eq_bond pBond, pSees⟩
    have qLive : F.incidence.SegmentIntact V (F.incidence.portEdge q') ∧ F.incidence.SeesAtom q' m := by
      apply (q1217_actual_fixed_live_geometry data wf regular S D q' m).mpr
      change M.SegmentIntact (S \ D) (M.portEdge (ports q').val) ∧ M.SeesAtom (ports q').val (decode m)
      rw [qDecoded]
      exact ⟨M.segmentIntact_of_piecePortForm_eq_bond qBond, qSees⟩
    refine ⟨p', q', pOwner', qOwner', ?_, ?_, pLive.2, qLive.2⟩
    · exact F.incidence.piecePortForm_eq_bond_of_seesAtom
        (generalCutOutputData_wellFormed data wf Sᶜ false).linePathWellFormed pLive.1
        nMember (by rw [pOwner']; exact Ne.symm different) pLive.2
    · exact F.incidence.piecePortForm_eq_bond_of_seesAtom
        (generalCutOutputData_wellFormed data wf Sᶜ false).linePathWellFormed qLive.1
        mMember (by rw [qOwner']; exact different) qLive.2

end Boltzmann.HardSphere
