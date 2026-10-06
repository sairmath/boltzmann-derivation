module

public import Boltzmann.Estimates.Prop1217ActualFreeAfterFixing

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere
open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents GeneralCutOutputRegular

/-- The original erased-atom shape survives into the same actual free output. -/
theorem q1217_source_after_fixing_actual_free
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    (A : Finset data.incidence.Atom) :
    let F := generalCutOutputData data wf A true
    let atoms := generalCutOutputAtomEquiv data wf A true
    let ports := generalCutOutputPortEquiv data wf A true
    let decode := fun a : F.incidence.Atom => (atoms a).val
    ∀ (n n' : F.incidence.Atom) (p : F.incidence.Port), F.incidence.portAtom p = n' →
      data.incidence.IsThirtyThreeAAfterFixing Finset.univ (decode n) (decode n')
        (ports p).val → F.incidence.IsThirtyThreeAAfterFixing Finset.univ n n' p := by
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
  let wfF := generalCutOutputData_wellFormed data wf A true
  have regF := generalCutOutputData_isRegular data wf A regular true
  have degree : F.incidence.pieceDegree (Finset.univ.erase n) {n'} n' = 3 := by
    have same := p1218_actual_free_output_degree_sdiff data wf A deleted inside n'
    rw [nativeState, originalState] at same
    rw [F.incidence.pieceDegree_eq_degreeIn wfF.linePathWellFormed regF
      (Finset.mem_singleton_self n')]
    rw [same, ← M.pieceDegree_eq_degreeIn wf.linePathWellFormed regular
      (Finset.mem_singleton_self _)]
    exact shape.1
  have originalFixed (q : F.incidence.Port)
      (member : q ∈ insert p (F.incidence.fixedPiecePortsAt (Finset.univ.erase n) {n'} n')) :
      (ports q).val ∈ insert (ports p).val
        (M.fixedPiecePortsAt (Finset.univ.erase (decode n)) {decode n'} (decode n')) := by
    rcases Finset.mem_insert.mp member with equal | old
    · exact Finset.mem_insert.mpr (Or.inl (congrArg (fun r => (ports r).val) equal))
    · obtain ⟨atQ, fixed⟩ := (F.incidence.mem_fixedPiecePortsAt _ _ _ _).mp old
      apply Finset.mem_insert_of_mem
      apply (M.mem_fixedPiecePortsAt _ _ _ _).mpr
      refine ⟨(owners q).trans (congrArg decode atQ), ?_⟩
      exact (form q atQ).symm.trans fixed
  refine ⟨degree, ?_, ?_, ?_⟩
  · intro fixed
    exact shape.2.1 ((form p atP).symm.trans fixed)
  · intro kind
    have originalKind : M.atomKind (decode n') = .C := (kinds n').symm.trans kind
    rcases shape.2.2.1 originalKind with top | bottom
    · left
      intro q member
      exact (sides q).trans (top (ports q).val (originalFixed q member))
    · right
      intro q member
      exact (sides q).trans (bottom (ports q).val (originalFixed q member))
  · intro kind q member r member' different linked
    have differentOriginal : (ports q).val ≠ (ports r).val := by
      intro equal
      exact different (ports.injective (Subtype.ext equal))
    exact shape.2.2.2 ((kinds n').symm.trans kind)
      (ports q).val (originalFixed q member) (ports r).val (originalFixed r member')
      differentOriginal ((serial q r).mp linked)

end Boltzmann.HardSphere
