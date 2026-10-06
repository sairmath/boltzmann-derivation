module

public import Boltzmann.Estimates.Prop1217CompletedOriginalChoiceOneRun
public import Boltzmann.Estimates.Prop1217ActualChoiceOneHeadStrongGeometry
public import Boltzmann.Estimates.Prop1217ActualWholePairFreePortIsolated
public import Boltzmann.Estimates.Prop1217SourceAfterFixingActualFree

/-!
# The actual free carrier of the same original Choice1 head

Cut the literal original head pair as free, retaining its actual atom and
port decoders and every atom-free component allocated by Definition 8.3.
The original linked port certificate supplies the selected ports once.
Their whole-pair forms, regular-after-fixing laws and raw afterfix transport
produce the inputs of the actual whole-pair consumer without a native shape
or seven-edge premise.

The original physical support is constant on each maximal ov segment.
Only the two selected port phases are read back here through the existing
actual output reader. This is geometry and pointwise physical readback;
it does not reconstruct the same signed observable or assert an integral.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents GeneralCutOutputRegular
open RawIncidence.OvSegment RawIncidence.OvSegment.GeneralCutPhaseReader
open RawIncidence.OvSegment.AffectedSegmentPorts

noncomputable section
attribute [local instance] Classical.propDecidable Classical.decEq

private theorem source_pair_bond {M : RawIncidence} {n n' : M.Atom}
    (shape : (M.pairPiece n n').IsFortyFour) :
    (M.pairPiece n n').BondBetween n n' := by
  obtain ⟨a, b, distinct, carrier, bond, _first, _last⟩ := shape
  change ({n, n'} : Finset M.Atom) = {a, b} at carrier
  rcases pair_eq_cases distinct carrier.symm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact bond
  · obtain ⟨p, q, firstOwner, lastOwner, firstBond, lastBond, seesLast, seesFirst⟩ := bond
    exact ⟨q, p, lastOwner, firstOwner, lastBond, firstBond, seesFirst, seesLast⟩

/-- The SAME actual original Run head has a literal standalone free pair
carrier. Every native geometric conclusion is produced from the original
linked port certificate; its physical phase readers and empty allocation
remain those of the actual general cut. -/
theorem q1217_actual_choice_one_head_carrier
    (data : MoleculeData) (wf : data.WellFormed)
    (regular : data.incidence.IsRegular) (full : data.IsFull)
    (noTwo : data.incidence.NoTwoOvSegments) {d : ℕ}
    (D : data.incidence.SplittingData d) (n n' : data.incidence.Atom)
    (R : data.incidence.proposition1217Run)
    (head : R.steps.head? = some (Finset.univ, {n, n'}))
    (certificate : data.incidence.ActualStrongPairPorts D n n')
    (physical : ∀ e f : data.incidence.Edge, data.incidence.SameMaximalOvSegment e f →
      (D.x e, D.v e) = (D.x f, D.v f)) :
    let A : Finset data.incidence.Atom := {n, n'}
    let F := generalCutOutputData data wf A true
    let atoms := generalCutOutputAtomEquiv data wf A true
    let ports := generalCutOutputPortEquiv data wf A true
    let decode := fun a : F.incidence.Atom => (atoms a).val
    let nativeD := p1218_actual_output_splittingData data wf A true D
    R.steps.head? = some (Finset.univ, A) ∧
      F.WellFormed ∧ F.IsFull ∧ F.incidence.IsRegular ∧ F.incidence.NoTwoOvSegments ∧
      nativeD.eps = D.eps ∧
      (∀ a, nativeD.t a = D.t (decode a) ∧ nativeD.layer a = D.layer (decode a)) ∧
      (∀ edge, (nativeD.x edge, nativeD.v edge) =
        p1218_actual_output_phase_reader data wf A true d (fun e => (D.x e, D.v e)) edge) ∧
      (∀ edge : (MoleculeData.GeneralCutData.generalCutData data wf A).incidence.Edge,
        (MoleculeData.GeneralCutData.generalCutData data wf A).incidence.edgeForm edge = .emptyEnd →
          edge ∈ (MoleculeData.GeneralCutData.generalCutData data wf A).edgesInMoleculeComponents
            (generalCutOutputComponents data wf A true)) ∧
      ∃ (nativeN nativeN' : F.incidence.Atom)
        (originalFirst originalLast : data.incidence.Port)
        (first last : F.incidence.Port) (bond : F.incidence.Edge),
        decode nativeN = n ∧ decode nativeN' = n' ∧
        (ports first).val = originalFirst ∧ (ports last).val = originalLast ∧
        data.incidence.portAtom originalFirst = n ∧
        data.incidence.portAtom originalLast = n' ∧
        nativeN ≠ nativeN' ∧ ({nativeN, nativeN'} : Finset F.incidence.Atom) = Finset.univ ∧
        F.incidence.PieceIsFortyFour Finset.univ Finset.univ ∧
        F.incidence.portAtom first = nativeN ∧ F.incidence.portAtom last = nativeN' ∧
        (F.incidence.pairPiece nativeN nativeN').IsFreePort first ∧
        (F.incidence.pairPiece nativeN nativeN').IsFreePort last ∧
        (F.incidence.pairPiece nativeN nativeN').RegularAfterFixing first ∧
        (F.incidence.pairPiece nativeN nativeN').RegularAfterFixing last ∧
        (F.incidence.IsThirtyThreeAAfterFixing Finset.univ nativeN nativeN' last ∨
          F.incidence.IsThirtyThreeAAfterFixing Finset.univ nativeN' nativeN first) ∧
        F.incidence.edgeForm bond = .bond ∧
        (nativeD.x (F.incidence.portEdge first), nativeD.v (F.incidence.portEdge first)) =
          (D.x (data.incidence.portEdge originalFirst), D.v (data.incidence.portEdge originalFirst)) ∧
        (nativeD.x (F.incidence.portEdge last), nativeD.v (F.incidence.portEdge last)) =
          (D.x (data.incidence.portEdge originalLast), D.v (data.incidence.portEdge originalLast)) ∧
        dist (nativeD.x (F.incidence.portEdge first)) (nativeD.x (F.incidence.portEdge last)) ≤
          D.epsOneMinusUpsilon ∧
        dist (nativeD.v (F.incidence.portEdge first)) (nativeD.v (F.incidence.portEdge last)) ≤
          D.epsOneMinusUpsilon ∧
        F.incidence.SegmentIntact {F.incidence.portAtom first} (F.incidence.portEdge first) ∧
        F.incidence.SegmentIntact {F.incidence.portAtom last} (F.incidence.portEdge last) := by
  intro A F atoms ports decode nativeD
  let M := data.incidence
  let nativeN : F.incidence.Atom := atoms.symm ⟨n, by simp [A]⟩
  let nativeN' : F.incidence.Atom := atoms.symm ⟨n', by simp [A]⟩
  have firstRead : decode nativeN = n := congrArg Subtype.val (atoms.apply_symm_apply _)
  have lastRead : decode nativeN' = n' := congrArg Subtype.val (atoms.apply_symm_apply _)
  have decodeInjective : Function.Injective decode :=
    fun _ _ same => atoms.injective (Subtype.ext same)
  have nativePair : ({nativeN, nativeN'} : Finset F.incidence.Atom) = Finset.univ := by
    ext a
    constructor
    · intro _
      exact Finset.mem_univ _
    · intro _
      have member : decode a ∈ ({n, n'} : Finset M.Atom) :=
        of_decide_eq_true (atoms a).property
      rcases Finset.mem_insert.mp member with equal | member
      · exact Finset.mem_insert.mpr (Or.inl (decodeInjective (equal.trans firstRead.symm)))
      · exact Finset.mem_insert.mpr
          (Or.inr (Finset.mem_singleton.mpr
            (decodeInjective ((Finset.mem_singleton.mp member).trans lastRead.symm))))
  have decodedWhole : (Finset.univ : Finset F.incidence.Atom).image decode = A := by
    rw [← nativePair, Finset.image_insert, Finset.image_singleton, firstRead, lastRead]
  let wfF := generalCutOutputData_wellFormed data wf A true
  have fullF := ActualGeneralFreeFullness.generalCutOutput_free_isFull data wf A full
  have regularF := generalCutOutputData_isRegular data wf A regular true
  have noTwoF := p1218_actual_output_noTwoOvSegments data wf noTwo A true
  obtain ⟨kinds, owners, _, _sides, serial⟩ := p1218_actual_output_literal_decoders data wf A true
  let Y := M.pairPiece n n'
  let P := F.incidence.pairPiece nativeN nativeN'
  have rawForm (q : F.incidence.Port) :
      F.incidence.piecePortForm Finset.univ Finset.univ q = Y.portForm (ports q).val := by
    have read := p1218_actual_free_piece_portForm data wf regular A ∅
      (Finset.empty_subset A) Finset.univ q (Finset.mem_univ _)
    have raw : F.incidence.piecePortForm Finset.univ Finset.univ q =
        M.piecePortForm Finset.univ A (ports q).val := by
      simp only [Finset.notMem_empty, not_false_eq_true, Finset.filter_true,
        Finset.sdiff_empty] at read
      change F.incidence.piecePortForm Finset.univ Finset.univ q =
        M.piecePortForm Finset.univ ((Finset.univ : Finset F.incidence.Atom).image decode)
          (ports q).val at read
      rw [decodedWhole] at read
      exact read
    have member : M.portAtom (ports q).val ∈ ({n, n'} : Finset M.Atom) :=
      of_decide_eq_true (ports q).property
    exact raw.trans (CutComponent.piece_remainderOf_portForm M wf.linePathWellFormed
      wf.parentAcyclic regular Finset.univ {n, n'} member).symm
  have form (q : F.incidence.Port) : P.portForm q = Y.portForm (ports q).val := by
    unfold P pairPiece
    rw [nativePair]
    exact (CutComponent.piece_remainderOf_portForm F.incidence wfF.linePathWellFormed
      wfF.parentAcyclic regularF Finset.univ Finset.univ (Finset.mem_univ _)).trans (rawForm q)
  have liftPort (p : M.Port) (selected : M.portAtom p ∈ A) :
      ∃ q : F.incidence.Port, (ports q).val = p := by
    let q : F.incidence.Port := ports.symm ⟨p, by simpa only [decide_eq_true_eq] using selected⟩
    exact ⟨q, congrArg Subtype.val (ports.apply_symm_apply _)⟩
  have nativeOwner (q : F.incidence.Port) (a : F.incidence.Atom)
      (owner : M.portAtom (ports q).val = decode a) : F.incidence.portAtom q = a :=
    decodeInjective ((owners q).symm.trans owner)
  obtain ⟨different, originalFirst, originalLast, firstOwner, lastOwner, source44,
    firstFree, lastFree, firstRegular, lastRegular, after, closeX, closeV⟩ := certificate
  obtain ⟨first, firstPortRead⟩ := liftPort originalFirst (by rw [firstOwner]; simp [A])
  obtain ⟨last, lastPortRead⟩ := liftPort originalLast (by rw [lastOwner]; simp [A])
  have firstOwnerF : F.incidence.portAtom first = nativeN :=
    nativeOwner first nativeN (by rw [firstPortRead, firstOwner, firstRead])
  have lastOwnerF : F.incidence.portAtom last = nativeN' :=
    nativeOwner last nativeN' (by rw [lastPortRead, lastOwner, lastRead])
  have differentF : nativeN ≠ nativeN' :=
    fun same => different (firstRead.symm.trans ((congrArg decode same).trans lastRead))
  have freeF (q : F.incidence.Port) (free : Y.IsFreePort (ports q).val) : P.IsFreePort q := by
    refine ⟨?_, (form q).trans free.2⟩
    change F.incidence.portAtom q ∈ ({nativeN, nativeN'} : Finset F.incidence.Atom)
    rw [nativePair]
    exact Finset.mem_univ _
  have firstFreeF : P.IsFreePort first :=
    freeF first (by simpa only [firstPortRead] using firstFree)
  have lastFreeF : P.IsFreePort last :=
    freeF last (by simpa only [lastPortRead] using lastFree)
  have regularAtF (q : F.incidence.Port) (old : Y.RegularAfterFixing (ports q).val) :
      P.RegularAfterFixing q := by
    intro isO r linked
    have originalO : M.atomKind (M.portAtom (ports q).val) = .O :=
      (congrArg M.atomKind (owners q)).trans ((kinds (F.incidence.portAtom q)).symm.trans isO)
    exact (form r).trans (old originalO (ports r).val ((serial q r).mp linked))
  have firstRegularF : P.RegularAfterFixing first :=
    regularAtF first (by simpa only [firstPortRead] using firstRegular)
  have lastRegularF : P.RegularAfterFixing last :=
    regularAtF last (by simpa only [lastPortRead] using lastRegular)
  have afterF : F.incidence.IsThirtyThreeAAfterFixing Finset.univ nativeN nativeN' last ∨
      F.incidence.IsThirtyThreeAAfterFixing Finset.univ nativeN' nativeN first := by
    rcases after with forward | backward
    · apply Or.inl
      apply q1217_source_after_fixing_actual_free data wf regular A nativeN nativeN' last lastOwnerF
      change M.IsThirtyThreeAAfterFixing Finset.univ (decode nativeN) (decode nativeN')
        (ports last).val
      rw [firstRead, lastRead, lastPortRead]
      exact forward
    · apply Or.inr
      apply q1217_source_after_fixing_actual_free data wf regular A nativeN' nativeN first firstOwnerF
      change M.IsThirtyThreeAAfterFixing Finset.univ (decode nativeN') (decode nativeN)
        (ports first).val
      rw [firstRead, lastRead, firstPortRead]
      exact backward
  obtain ⟨p, q, pOwner, qOwner, pBond, qBond, pSees, qSees⟩ :=
    source_pair_bond source44
  obtain ⟨nativeP, pRead⟩ := liftPort p (by rw [pOwner]; simp [A])
  obtain ⟨nativeQ, qRead⟩ := liftPort q (by rw [qOwner]; simp [A])
  have nativeBond : F.incidence.PieceBondBetween Finset.univ Finset.univ nativeN nativeN' := by
    refine ⟨nativeP, nativeQ, nativeOwner nativeP nativeN ?_,
      nativeOwner nativeQ nativeN' ?_, ?_, ?_, ?_, ?_⟩
    · rw [pRead, pOwner, firstRead]
    · rw [qRead, qOwner, lastRead]
    · exact (rawForm nativeP).trans (by simpa only [pRead] using pBond)
    · exact (rawForm nativeQ).trans (by simpa only [qRead] using qBond)
    · apply (p1218_actual_free_output_seesAtom_iff data wf A nativeP nativeN').mpr
      change M.SeesAtom (ports nativeP).val (decode nativeN')
      rw [pRead, lastRead]
      exact pSees
    · apply (p1218_actual_free_output_seesAtom_iff data wf A nativeQ nativeN).mpr
      change M.SeesAtom (ports nativeQ).val (decode nativeN)
      rw [qRead, firstRead]
      exact qSees
  have degree (a : F.incidence.Atom) :
      F.incidence.pieceDegree Finset.univ Finset.univ a = 4 := by
    rw [F.incidence.pieceDegree_eq_degreeIn wfF.linePathWellFormed regularF (Finset.mem_univ _),
      F.incidence.degreeIn_univ_eq_degree wfF.linePathWellFormed wfF.parentAcyclic]
    exact (F.incidence.forall_degree_eq_four_iff_isFull wfF.linePathWellFormed wfF.parentAcyclic
      wfF.atomsHaveTwoTopPorts wfF.atomsHaveTwoBottomPorts).mpr fullF a
  have whole44 : F.incidence.PieceIsFortyFour Finset.univ Finset.univ :=
    ⟨nativeN, nativeN', differentF, nativePair.symm, nativeBond, degree _, degree _⟩
  have bondForm : F.incidence.edgeForm (F.incidence.portEdge nativeP) = .bond :=
    (F.incidence.piecePortForm_of_inside
      (F.incidence.segmentIntact_univ _) (F.incidence.segmentIntact_univ _)).symm.trans
        ((rawForm nativeP).trans (by simpa only [pRead] using pBond))
  have diagonal : OriginalAffectedBondDiagonal wf.linePathWellFormed A d
      (fun e => (D.x e, D.v e)) := by
    intro edgeClass firstBond lastBond
    let segment := canonicalOriginalSegment wf.linePathWellFormed edgeClass.val
    have firstSame := segment.sameMaximalOvSegment_firstEdge_of_mem
      ((mem_bondsInSegment segment firstBond.val).mp firstBond.property)
    have lastSame := segment.sameMaximalOvSegment_firstEdge_of_mem
      ((mem_bondsInSegment segment lastBond.val).mp lastBond.property)
    exact physical _ _ (M.sameMaximalOvSegment_trans (M.sameMaximalOvSegment_symm firstSame) lastSame)
  have phase (r : F.incidence.Port) :
      (nativeD.x (F.incidence.portEdge r), nativeD.v (F.incidence.portEdge r)) =
        (D.x (M.portEdge (ports r).val), D.v (M.portEdge (ports r).val)) := by
    let realization := generalCutOutputRealization data wf A true
    have incident : F.incidence.portEdge r =
        realization.edgeEquiv (realization.portEquiv.symm r).edge := by
      simpa only [Equiv.apply_symm_apply] using
        realization.portEdge_map (realization.portEquiv.symm r)
    rw [p1218_actual_output_splittingData_phase]
    change generalCutPhaseReader wf.linePathWellFormed wf.parentAcyclic A d (fun e => (D.x e, D.v e))
      (realization.edgeEquiv.symm (F.incidence.portEdge r)).val = _
    rw [incident, Equiv.symm_apply_apply]
    exact generalCutPhaseReader_port wf.linePathWellFormed wf.parentAcyclic A d
      (fun e => (D.x e, D.v e)) diagonal (ports r).val
  have firstPhase : (nativeD.x (F.incidence.portEdge first), nativeD.v (F.incidence.portEdge first)) =
      (D.x (M.portEdge originalFirst), D.v (M.portEdge originalFirst)) := by
    simpa only [firstPortRead] using phase first
  have lastPhase : (nativeD.x (F.incidence.portEdge last), nativeD.v (F.incidence.portEdge last)) =
      (D.x (M.portEdge originalLast), D.v (M.portEdge originalLast)) := by
    simpa only [lastPortRead] using phase last
  refine ⟨head, wfF, fullF, regularF, noTwoF, rfl, fun _ => ⟨rfl, rfl⟩,
    p1218_actual_output_splittingData_phase data wf A true D,
    generalCutOutput_empty_edge_free data wf A, nativeN, nativeN', originalFirst, originalLast,
    first, last, F.incidence.portEdge nativeP, firstRead, lastRead, firstPortRead, lastPortRead,
    firstOwner, lastOwner, differentF, nativePair, whole44, firstOwnerF, lastOwnerF,
    firstFreeF, lastFreeF, firstRegularF, lastRegularF, afterF, bondForm,
    firstPhase, lastPhase, ?_, ?_, ?_, ?_⟩
  · calc
      _ = dist (D.x (M.portEdge originalFirst)) (D.x (M.portEdge originalLast)) :=
        congrArg₂ dist (congrArg Prod.fst firstPhase) (congrArg Prod.fst lastPhase)
      _ ≤ _ := closeX
  · calc
      _ = dist (D.v (M.portEdge originalFirst)) (D.v (M.portEdge originalLast)) :=
        congrArg₂ dist (congrArg Prod.snd firstPhase) (congrArg Prod.snd lastPhase)
      _ ≤ _ := closeV
  · exact q1217_actual_whole_pair_free_port_segment_isolated F.incidence
      wfF.linePathWellFormed wfF.parentAcyclic regularF nativeN nativeN' nativePair
      first firstFreeF firstRegularF
  · exact q1217_actual_whole_pair_free_port_segment_isolated F.incidence
      wfF.linePathWellFormed wfF.parentAcyclic regularF nativeN nativeN' nativePair
      last lastFreeF lastRegularF

end
end Boltzmann.HardSphere
