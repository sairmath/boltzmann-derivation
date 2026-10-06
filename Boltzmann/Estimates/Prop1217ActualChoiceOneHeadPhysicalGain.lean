module

public import Boltzmann.Estimates.Prop1217ActualChoiceOneHeadCarrier
public import Boltzmann.Estimates.Prop1217ActualUniformStrongPairPorts
public import Boltzmann.Estimates.Prop1217ActualWholePairStrongCloseGain
public import Boltzmann.Molecule.OriginalNonserialCCNativeWeight

/-!
# Physical signed-Q gain on the same actual Choice1 head carrier

The uniform original cell chooses its two physical ports once. The real
head carrier supplies whole FortyFour and an actual bond; the same chosen
original ports are lifted literally into that carrier. Actual output
readback and original physical support transport both uniform near clauses
to every nonzero point of the same native signed observable.

The existing whole-pair consumer produces integrability and the original
coefficient, including the complete spectator box mass. This estimate is
on the actual free pair output. It does not reconstruct an integral over
the entire original ambient molecule.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents GeneralCutOutputRegular
open RawIncidence.OvSegment RawIncidence.OvSegment.AffectedSegmentPorts
open RawIncidence.OvSegment.GeneralCutPhaseReader
open Boltzmann.Molecule.ActualNativeFreeSpine
open Boltzmann.Estimates.ActualWholePairStrongCloseGain

noncomputable section
attribute [local instance] Classical.propDecidable Classical.decEq

private theorem actual_head_port_phase
    (data : MoleculeData) (wf : data.WellFormed) (A : Finset data.incidence.Atom)
    {d : ℕ} (z : Definition94Variables d data.incidence)
    (physical : ∀ e f : data.incidence.Edge, data.incidence.SameMaximalOvSegment e f →
      z.1 e = z.1 f)
    (p : (generalCutOutputData data wf A true).incidence.Port) :
    (q1217ActualOutputState data wf A true d z).1
        ((generalCutOutputData data wf A true).incidence.portEdge p) =
      z.1 (data.incidence.portEdge (generalCutOutputPortEquiv data wf A true p).val) := by
  let M := data.incidence
  have diagonal : OriginalAffectedBondDiagonal wf.linePathWellFormed A d z.1 := by
    intro edgeClass first last
    let segment := canonicalOriginalSegment wf.linePathWellFormed edgeClass.val
    have firstSame := segment.sameMaximalOvSegment_firstEdge_of_mem
      ((mem_bondsInSegment segment first.val).mp first.property)
    have lastSame := segment.sameMaximalOvSegment_firstEdge_of_mem
      ((mem_bondsInSegment segment last.val).mp last.property)
    exact physical _ _ (M.sameMaximalOvSegment_trans (M.sameMaximalOvSegment_symm firstSame) lastSame)
  let r := generalCutOutputRealization data wf A true
  have incident : (generalCutOutputData data wf A true).incidence.portEdge p =
      r.edgeEquiv (r.portEquiv.symm p).edge := by
    simpa only [Equiv.apply_symm_apply] using r.portEdge_map (r.portEquiv.symm p)
  change generalCutPhaseReader wf.linePathWellFormed wf.parentAcyclic A d z.1
    (r.edgeEquiv.symm ((generalCutOutputData data wf A true).incidence.portEdge p)).val = _
  rw [incident, Equiv.symm_apply_apply]
  exact generalCutPhaseReader_port wf.linePathWellFormed wf.parentAcyclic A d z.1 diagonal
    (generalCutOutputPortEquiv data wf A true p).val

/-- The same actual head and uniform original port cell give raw-source L1
and the signed-Q strong-close gain on the literal free pair output. Close
support is derived from the original cell and actual readback, and every
empty spectator retains its complete normalized box mass. -/
theorem q1217_actual_choice_one_head_physical_gain
    {d : ℕ} (dimension : 2 ≤ d) (data : MoleculeData) (wf : data.WellFormed)
    (regular : data.incidence.IsRegular) (full : data.IsFull)
    (noTwo : data.incidence.NoTwoOvSegments) (D : data.incidence.SplittingData d)
    (n n' : data.incidence.Atom) (R : data.incidence.proposition1217Run)
    (head : R.steps.head? = some (Finset.univ, {n, n'}))
    (cell : Set (Definition94Variables d data.incidence))
    (point : Definition94Variables d data.incidence) (pointMember : point ∈ cell)
    (certificate : data.incidence.ActualUniformStrongPairPorts D cell n n')
    (physical : ∀ z ∈ cell, ∀ e f : data.incidence.Edge,
      data.incidence.SameMaximalOvSegment e f → z.1 e = z.1 f)
    (small : D.eps ≤ 1) {L : ℝ} (large : 0 < L)
    (tau : PositiveLayerWidth) (Cstar B : ℝ) :
    let A : Finset data.incidence.Atom := {n, n'}
    let F := generalCutOutputData data wf A true
    let wfF := generalCutOutputData_wellFormed data wf A true
    ∀ (centers : F.incidence.Edge → Position d)
      (Q : Definition73AllEdgeRealAssociatedVariables d F.incidence → ℝ),
      Measurable Q → (∀ state, |Q state| ≤ B) →
      (∀ state, Q state ≠ 0 →
        (∀ edge : F.incidence.Edge,
          ‖(state.1 edge).1 - centers edge‖ ≤ L ^ Cstar ∧ ‖(state.1 edge).2‖ ≤ L ^ Cstar) ∧
        state.2 ∈ definition73RealAssociatedTimeDomain F.layers tau) →
      (∀ state, Q state ≠ 0 →
        ∃ z ∈ cell, q1217ActualOutputState data wf A true d z = state) →
      ∃ bond : F.incidence.Edge, F.incidence.edgeForm bond = .bond ∧
        Integrable Q (actualSource F wfF d D.eps) ∧
        |definition73AssociatedEpsilonFactor d F.incidence D.eps *
          ∫ state, Q state ∂actualSource F wfF d D.eps| ≤
          pairGainCoefficient d D.eps L tau Cstar (upsilon d) B *
            (spectatorBoxMass F d D.eps L Cstar centers bond).toReal := by
  intro A F wfF centers Q measurable bounded support cellSupport
  let M := data.incidence
  let atoms := generalCutOutputAtomEquiv data wf A true
  let ports := generalCutOutputPortEquiv data wf A true
  let decode := fun a : F.incidence.Atom => (atoms a).val
  obtain ⟨different, originalFirst, originalLast, owner, owner', source44,
    free, free', regularAt, regularAt', after, uniformX, uniformV⟩ := certificate
  have atPoint : M.ActualStrongPairPorts (q1217PhysicalStateData D point) n n' :=
    ⟨different, originalFirst, originalLast, owner, owner', source44,
      free, free', regularAt, regularAt', after, uniformX point pointMember, uniformV point pointMember⟩
  obtain ⟨_head, _wf, _full, regularF, _noTwo, _epsilon, _clocks, _readers, _emptyAllocation,
    nativeN, nativeN', _oldFirst, _oldLast, _oldNativeFirst, _oldNativeLast, bond,
    firstRead, lastRead, _firstPortRead, _lastPortRead, _firstOwner, _lastOwner,
    differentF, nativePair, whole44, _nativeOwner, _nativeOwner', _nativeFree, _nativeFree',
    _nativeRegular, _nativeRegular', _nativeAfter, bondForm, _firstPhase, _lastPhase,
    _nearX, _nearV, _isolatedFirst, _isolatedLast⟩ :=
    q1217_actual_choice_one_head_carrier data wf regular full noTwo
      (q1217PhysicalStateData D point) n n' R head atPoint (physical point pointMember)
  change decode nativeN = n at firstRead
  change decode nativeN' = n' at lastRead
  have decodeInjective : Function.Injective decode :=
    fun _ _ same => atoms.injective (Subtype.ext same)
  obtain ⟨kinds, owners, _, _sides, serial⟩ := p1218_actual_output_literal_decoders data wf A true
  let first : F.incidence.Port := ports.symm ⟨originalFirst, by simp [owner, A]⟩
  let last : F.incidence.Port := ports.symm ⟨originalLast, by simp [owner', A]⟩
  have firstPortRead : (ports first).val = originalFirst :=
    congrArg Subtype.val (ports.apply_symm_apply _)
  have lastPortRead : (ports last).val = originalLast :=
    congrArg Subtype.val (ports.apply_symm_apply _)
  have firstOwnerF : F.incidence.portAtom first = nativeN := by
    apply decodeInjective
    exact (owners first).symm.trans
      ((congrArg M.portAtom firstPortRead).trans (owner.trans firstRead.symm))
  have lastOwnerF : F.incidence.portAtom last = nativeN' := by
    apply decodeInjective
    exact (owners last).symm.trans
      ((congrArg M.portAtom lastPortRead).trans (owner'.trans lastRead.symm))
  have decodedWhole : (Finset.univ : Finset F.incidence.Atom).image decode = A := by
    rw [← nativePair, Finset.image_insert, Finset.image_singleton, firstRead, lastRead]
  let Y := M.pairPiece n n'
  let P := F.incidence.pairPiece nativeN nativeN'
  have form (p : F.incidence.Port) : P.portForm p = Y.portForm (ports p).val := by
    have read := p1218_actual_free_piece_portForm data wf regular A ∅
      (Finset.empty_subset A) Finset.univ p (Finset.mem_univ _)
    have raw : F.incidence.piecePortForm Finset.univ Finset.univ p =
        M.piecePortForm Finset.univ A (ports p).val := by
      simp only [Finset.notMem_empty, not_false_eq_true, Finset.filter_true,
        Finset.sdiff_empty] at read
      change F.incidence.piecePortForm Finset.univ Finset.univ p =
        M.piecePortForm Finset.univ (Finset.univ.image decode) (ports p).val at read
      rw [decodedWhole] at read
      exact read
    have member : M.portAtom (ports p).val ∈ ({n, n'} : Finset M.Atom) :=
      of_decide_eq_true (ports p).property
    have originalForm := CutComponent.piece_remainderOf_portForm M wf.linePathWellFormed
      wf.parentAcyclic regular Finset.univ {n, n'} member
    unfold P pairPiece
    rw [nativePair]
    exact (CutComponent.piece_remainderOf_portForm F.incidence wfF.linePathWellFormed
      wfF.parentAcyclic regularF Finset.univ Finset.univ (Finset.mem_univ _)).trans
        (raw.trans originalForm.symm)
  have freeAt (p : F.incidence.Port) (old : Y.IsFreePort (ports p).val) : P.IsFreePort p := by
    refine ⟨?_, (form p).trans old.2⟩
    change F.incidence.portAtom p ∈ ({nativeN, nativeN'} : Finset F.incidence.Atom)
    rw [nativePair]
    exact Finset.mem_univ _
  have firstFree : P.IsFreePort first := freeAt first (by simpa only [firstPortRead] using free)
  have lastFree : P.IsFreePort last := freeAt last (by simpa only [lastPortRead] using free')
  have regularAtF (p : F.incidence.Port) (old : Y.RegularAfterFixing (ports p).val) :
      P.RegularAfterFixing p := by
    intro isO q linked
    have originalO : M.atomKind (M.portAtom (ports p).val) = .O :=
      (congrArg M.atomKind (owners p)).trans ((kinds (F.incidence.portAtom p)).symm.trans isO)
    exact (form q).trans (old originalO (ports q).val ((serial p q).mp linked))
  have firstRegular : P.RegularAfterFixing first :=
    regularAtF first (by simpa only [firstPortRead] using regularAt)
  have lastRegular : P.RegularAfterFixing last :=
    regularAtF last (by simpa only [lastPortRead] using regularAt')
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
  have near (state : Definition73AllEdgeRealAssociatedVariables d F.incidence)
      (nonzero : Q state ≠ 0) :
      dist (state.1 (F.incidence.portEdge first)).1 (state.1 (F.incidence.portEdge last)).1 ≤
          D.eps ^ (1 - upsilon d) ∧
        dist (state.1 (F.incidence.portEdge first)).2 (state.1 (F.incidence.portEdge last)).2 ≤
          D.eps ^ (1 - upsilon d) := by
    obtain ⟨z, member, rfl⟩ := cellSupport state nonzero
    have firstPhase := actual_head_port_phase data wf A z (physical z member) first
    have lastPhase := actual_head_port_phase data wf A z (physical z member) last
    rw [firstPortRead] at firstPhase
    rw [lastPortRead] at lastPhase
    rw [firstPhase, lastPhase]
    exact ⟨uniformX z member, uniformV z member⟩
  have close : ∀ state, Q state ≠ 0 →
      ‖(state.1 (F.incidence.portEdge last)).1 - (state.1 (F.incidence.portEdge first)).1‖ ≤
          D.eps ^ (1 - upsilon d) ∧
        ‖(state.1 (F.incidence.portEdge last)).2 - (state.1 (F.incidence.portEdge first)).2‖ ≤
          D.eps ^ (1 - upsilon d) := by
    intro state nonzero
    constructor
    · rw [← dist_eq_norm]
      exact (dist_comm _ _).le.trans (near state nonzero).1
    · rw [← dist_eq_norm]
      exact (dist_comm _ _).le.trans (near state nonzero).2
  have upsilonRange : 0 < upsilon d ∧ upsilon d < 1 / (4 * (d : ℝ)) := by
    have original := OriginalNonserialCCNativeWeight.paper_upsilon_range
      (d := d) (by omega)
    have positiveDimension : (0 : ℝ) < (d : ℝ) := by
      exact_mod_cast (show 0 < d by omega)
    have comparison : 1 / (6 * (d : ℝ)) ≤ 1 / (4 * (d : ℝ)) :=
      one_div_le_one_div_of_le (by positivity) (by nlinarith)
    exact ⟨original.1, original.2.trans_le comparison⟩
  refine ⟨bond, bondForm, ?_⟩
  rcases afterF with forward | backward
  · exact q1217_actual_whole_pair_integrable_and_abs_jointIntegral_le dimension F wfF whole44
      nativeN nativeN' differentF nativePair first last firstOwnerF lastOwnerF
      firstFree lastFree firstRegular lastRegular forward bond bondForm
      D.eps_pos small large tau centers Cstar (upsilon d) B upsilonRange Q measurable bounded support close
  · have swappedPair : ({nativeN', nativeN} : Finset F.incidence.Atom) = Finset.univ := by
      simpa only [Finset.pair_comm nativeN' nativeN] using nativePair
    have swappedPiece : F.incidence.pairPiece nativeN' nativeN = P := by
      simp only [P, pairPiece, Finset.pair_comm nativeN' nativeN]
    have swappedClose : ∀ state, Q state ≠ 0 →
        ‖(state.1 (F.incidence.portEdge first)).1 - (state.1 (F.incidence.portEdge last)).1‖ ≤
            D.eps ^ (1 - upsilon d) ∧
          ‖(state.1 (F.incidence.portEdge first)).2 - (state.1 (F.incidence.portEdge last)).2‖ ≤
            D.eps ^ (1 - upsilon d) := by
      intro state nonzero
      constructor
      · rw [← dist_eq_norm]
        exact (near state nonzero).1
      · rw [← dist_eq_norm]
        exact (near state nonzero).2
    exact q1217_actual_whole_pair_integrable_and_abs_jointIntegral_le dimension F wfF whole44
      nativeN' nativeN differentF.symm swappedPair last first lastOwnerF firstOwnerF
      (by simpa only [swappedPiece] using lastFree)
      (by simpa only [swappedPiece] using firstFree)
      (by simpa only [swappedPiece] using lastRegular)
      (by simpa only [swappedPiece] using firstRegular) backward bond bondForm
      D.eps_pos small large tau centers Cstar (upsilon d) B upsilonRange Q measurable bounded support
      swappedClose

end
end Boltzmann.HardSphere
