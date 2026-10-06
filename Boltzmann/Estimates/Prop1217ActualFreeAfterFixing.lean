module

public import Boltzmann.Molecule.Cutting.Prop1218ActualFreePieceForms

/-!
# The actual free output retains the original after-fixing shape

This is the erased-state clause of Definition12.4, on the literal atom and
port decoders of the same actual free cut. Fixed ports, sides and O-serial
pairs all retain their original identities. No target shape is supplied.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere
open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents GeneralCutOutputRegular

/-- Transport the real erased-atom shape used by Definition12.4 from the
standalone free output to its original source. -/
theorem q1217_actual_free_after_fixing
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    (A : Finset data.incidence.Atom) :
    let F := generalCutOutputData data wf A true
    let atoms := generalCutOutputAtomEquiv data wf A true
    let ports := generalCutOutputPortEquiv data wf A true
    let decode := fun a : F.incidence.Atom => (atoms a).val
    ∀ (n n' : F.incidence.Atom) (p : F.incidence.Port), F.incidence.portAtom p = n' →
      F.incidence.IsThirtyThreeAAfterFixing Finset.univ n n' p →
      data.incidence.IsThirtyThreeAAfterFixing Finset.univ (decode n) (decode n')
        (ports p).val := by
  intro F atoms ports decode n n' p atP shape
  let M := data.incidence
  let deleted : Finset M.Atom := {decode n}
  have inside : deleted ⊆ A :=
    Finset.singleton_subset_iff.mpr (of_decide_eq_true (atoms n).property)
  have injective : Function.Injective decode := fun _ _ h => atoms.injective (Subtype.ext h)
  have nativeState : (Finset.univ.filter (fun a : F.incidence.Atom => decode a ∉ deleted)) =
      Finset.univ.erase n := by
    ext a
    simp only [deleted, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton, injective.eq_iff, Finset.mem_erase, and_true]
  have originalState : Finset.univ \ deleted = Finset.univ.erase (decode n) := by
    ext a
    simp only [deleted, Finset.mem_sdiff, Finset.mem_univ, true_and,
      Finset.mem_singleton, Finset.mem_erase, and_true]
  obtain ⟨kinds, owners, _, sides, serial⟩ := p1218_actual_output_literal_decoders data wf A true
  have form (q : F.incidence.Port) (atQ : F.incidence.portAtom q = n') :
      F.incidence.piecePortForm (Finset.univ.erase n) {n'} q =
        M.piecePortForm (Finset.univ.erase (decode n)) {decode n'} (ports q).val := by
    have read := p1218_actual_free_piece_portForm data wf regular A deleted inside {n'} q
      (Finset.mem_singleton.mpr atQ)
    change F.incidence.piecePortForm (Finset.univ.filter (fun a => decode a ∉ deleted)) {n'} q =
      M.piecePortForm (Finset.univ \ deleted) (({n'} : Finset F.incidence.Atom).image decode)
        (ports q).val at read
    simpa only [nativeState, originalState, Finset.image_singleton] using read
  have degree : M.pieceDegree (Finset.univ.erase (decode n)) {decode n'} (decode n') = 3 := by
    let wfF := generalCutOutputData_wellFormed data wf A true
    have regF := generalCutOutputData_isRegular data wf A regular true
    have same := p1218_actual_free_output_degree_sdiff data wf A deleted inside n'
    rw [nativeState, originalState] at same
    rw [M.pieceDegree_eq_degreeIn wf.linePathWellFormed regular (Finset.mem_singleton_self _)]
    rw [← same, ← F.incidence.pieceDegree_eq_degreeIn wfF.linePathWellFormed regF
      (Finset.mem_singleton_self n')]
    exact shape.1
  have liftFixed (q : M.Port)
      (member : q ∈ insert (ports p).val
        (M.fixedPiecePortsAt (Finset.univ.erase (decode n)) {decode n'} (decode n'))) :
      ∃ r : F.incidence.Port, (ports r).val = q ∧
        r ∈ insert p (F.incidence.fixedPiecePortsAt (Finset.univ.erase n) {n'} n') := by
    rcases Finset.mem_insert.mp member with equal | old
    · exact ⟨p, equal.symm, Finset.mem_insert_self _ _⟩
    · obtain ⟨atQ, fixed⟩ := (M.mem_fixedPiecePortsAt _ _ _ _).mp old
      have selected : decide (M.portAtom q ∈ A) = true := by
        rw [atQ]
        exact (atoms n').property
      let r := ports.symm ⟨q, selected⟩
      have decoded : (ports r).val = q := congrArg Subtype.val (ports.apply_symm_apply _)
      have owner : F.incidence.portAtom r = n' := by
        apply injective
        exact (owners r).symm.trans ((congrArg M.portAtom decoded).trans atQ)
      refine ⟨r, decoded, Finset.mem_insert_of_mem ?_⟩
      apply (F.incidence.mem_fixedPiecePortsAt _ _ _ _).mpr
      refine ⟨owner, ?_⟩
      rw [form r owner, decoded]
      exact fixed
  refine ⟨degree, ?_, ?_, ?_⟩
  · intro fixed
    exact shape.2.1 ((form p atP).trans fixed)
  · intro kind
    have nativeKind : F.incidence.atomKind n' = .C := (kinds n').trans kind
    rcases shape.2.2.1 nativeKind with top | bottom
    · left
      intro q member
      obtain ⟨r, decoded, native⟩ := liftFixed q member
      exact (congrArg M.portSide decoded).symm.trans ((sides r).symm.trans (top r native))
    · right
      intro q member
      obtain ⟨r, decoded, native⟩ := liftFixed q member
      exact (congrArg M.portSide decoded).symm.trans ((sides r).symm.trans (bottom r native))
  · intro kind q member r member' different linked
    obtain ⟨q', decodedQ, nativeQ⟩ := liftFixed q member
    obtain ⟨r', decodedR, nativeR⟩ := liftFixed r member'
    have nativeDifferent : q' ≠ r' := by
      intro equal
      exact different (decodedQ.symm.trans ((congrArg (fun a => (ports a).val) equal).trans decodedR))
    apply shape.2.2.2 ((kinds n').trans kind) q' nativeQ r' nativeR nativeDifferent
    apply (serial q' r').mpr
    rwa [decodedQ, decodedR]

end Boltzmann.HardSphere
