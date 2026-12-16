module

public import Boltzmann.Molecule.Section14RootFirstDown

/-!
# Complete positive-pair DOWN execution with the root cut first

Extend the proved legal root-first prefix using the existing terminating
counted DOWN execution. The same original-rho identity forces a pair in
this selected execution. Its chronological record begins with the literal
root singleton, so a root-segment free reference is earlier than its first
pair. This supplies the remaining initial-fixed-end case in Point 5.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.LabeledMolecule
open Classical RetainedFixedTopDisintegration
open scoped NNReal
noncomputable section

/-- Produce a complete actual elementary DOWN record with the original
root singleton first and a positive pair count in that same execution. -/
theorem section14RegularizedData_physical_root_first_recorded_down
    (M : LabeledMolecule) (uniqueRoot : MoleculeData.HasUniqueRootLabeledOne M)
    (connected : ∀ line : M.data.incidence.Line,
      HardSphere.definition57ExactComponentOfLine M (M.section14RootLine uniqueRoot) =
        HardSphere.definition57ExactComponentOfLine M line)
    (hasAtom : Nonempty M.data.incidence.Atom) (noLinks : M.data.incidence.linkCount = 0)
    {d N : ℕ} {epsilon : ℝ} {gamma : HardSphere.RawTrajectory d N} {tau : ℝ≥0}
    (reduction : AssociatedTopologicalReduction M.data epsilon gamma tau)
    (presentations : M.data.incidence.Definition73AtomBranchPresentationFamily)
    (contacts : ∀ atom : M.data.incidence.Atom,
      (reduction.absoluteClockEdgePhase, reduction.absoluteClockAtomTimes) ∈
        (presentations atom).definition73RegularContactStateSet epsilon)
    (positive : 0 < M.data.incidence.recollisionNumber M.wellFormed.bondOrientation Finset.univ) :
    let output := (M.section14RegularizedData uniqueRoot connected hasAtom noLinks).incidence
    ∃ (fin : RawIncidence.DownState output) (R : output.proposition1217Run)
      (rest : List (Finset output.Atom × Finset output.Atom)),
      R.start = Finset.univ ∧ R.remaining = ∅ ∧
      R.steps = (Finset.univ, {M.section14RootAtom uniqueRoot connected hasAtom}) :: rest ∧
      output.proposition133DownRecordedRun output.initialDownState R.steps fin ∧
      1 ≤ (R.steps.countP fun entry => decide (output.PieceIsThirtyThreeA entry.1 entry.2)) := by
  let output := (M.section14RegularizedData uniqueRoot connected hasAtom noLinks).incidence
  let boundary := M.section14RootBoundary uniqueRoot connected hasAtom
  let root := M.section14RootSegmentFixedTop uniqueRoot connected hasAtom
  let rootAtom := M.section14RootAtom uniqueRoot connected hasAtom
  obtain ⟨chosen, after, choice, chosenRemaining, cut, afterRemaining, degree⟩ :=
    M.section14RegularizedData_physical_root_first_steps uniqueRoot connected hasAtom noLinks
      reduction presentations contacts
  have path := Section14RootSegment.incidence_linePathWellFormed root
    boundary.wellFormed.linePathWellFormed boundary.wellFormed.parentAcyclic
  have acyclic := Section14RootSegment.incidence_parentAcyclic root boundary.wellFormed.parentAcyclic
  have regular := M.section14RegularizedData_isRegular uniqueRoot connected hasAtom noLinks
  have top : output.AtomsHaveTwoTopPorts := boundary.wellFormed.atomsHaveTwoTopPorts
  have bottom : output.AtomsHaveTwoBottomPorts := boundary.wellFormed.atomsHaveTwoBottomPorts
  have noTwo := M.section14RegularizedData_noTwoOvSegments uniqueRoot connected hasAtom noLinks
    (reduction.noTwoOvSegments_of_regularContact presentations contacts)
  have invariant : output.DownInvariant output.initialDownState :=
    ⟨fun x hx => absurd hx (Finset.notMem_empty x), Or.inl ⟨rfl, rfl⟩,
      fun n hn => absurd hn.symm (Finset.singleton_ne_empty n)⟩
  have mono := output.monoDownProperty_initialDownState
    (M.section14RegularizedData_down_boundary uniqueRoot connected hasAtom noLinks).1
  have chosenInv := choice.downInvariant invariant
  have chosenMono := output.monoDownProperty_step path acyclic regular top bottom choice invariant mono
  have afterInv := cut.downInvariant chosenInv
  have afterMono := output.monoDownProperty_step path acyclic regular top bottom cut chosenInv chosenMono
  obtain ⟨fin, two, four, pair, tailRun, done⟩ :=
    output.downExists_countedRun path acyclic regular top bottom after afterInv afterMono
  have wholeRun : output.DownCountedRun output.initialDownState fin two four pair :=
    .bookkeeping choice rfl (.cutThree cut rfl degree tailRun)
  have positivePair : 1 ≤ pair := by
    have balance := output.downIdentity_twelve_one path acyclic regular noTwo wholeRun invariant done
    change (four : ℤ) - ((two : ℤ) + (pair : ℤ)) = output.sigmaCount Finset.univ at balance
    rw [M.section14RegularizedData_sigmaCount uniqueRoot connected hasAtom noLinks] at balance
    by_contra notPositive
    have pairZero : pair = 0 := by omega
    have lower : output.AllDegreeAtLeastThree output.initialDownState.remaining := by
      intro atom _
      change 3 ≤ output.degreeIn Finset.univ atom
      have bounds := (M.section14RegularizedData_down_boundary uniqueRoot connected hasAtom noLinks).2 atom
      rw [← output.degreeIn_univ_eq_degree path acyclic] at bounds
      rcases bounds with bounds | bounds <;> omega
    have twoZero := output.downCountTwo_eq_zero_of_countPair_eq_zero path acyclic regular top bottom
      noTwo wholeRun invariant lower pairZero
    omega
  obtain ⟨tail, tailStart, tailFinish, recorded, _, tailPair, _⟩ :=
    output.p133_downCountedRun_elementary_replay path acyclic regular noTwo top bottom tailRun afterInv afterMono
  have nextStart : tail.start = Finset.univ \ {rootAtom} := by
    simpa only [Finset.sdiff_singleton_eq_erase] using tailStart.trans afterRemaining
  have rootDegree : output.degreeIn Finset.univ rootAtom = 3 := chosenRemaining ▸ degree
  have rootThree := output.pieceIsThree_of_degreeIn_eq_three path regular rootDegree
  have elementary : output.PieceIsElementary Finset.univ {rootAtom} := Or.inr (Or.inl rootThree)
  let R := output.p1218_upPrependPiece Finset.univ {rootAtom} tail nextStart (Finset.subset_univ _) elementary
  have rootRecorded : output.proposition133DownRecordedRun chosen
      ((Finset.univ, {rootAtom}) :: tail.steps) fin := by
    simpa only [chosenRemaining] using
      (RawIncidence.proposition133DownRecordedRun.cut cut (Finset.singleton_nonempty _) recorded)
  have notPair : ¬ output.PieceIsThirtyThreeA Finset.univ {rootAtom} := by
    intro shape
    have card := output.card_eq_two_of_pieceIsThirtyThree shape.1
    exact (by decide : ¬ (1 : ℕ) = 2) ((Finset.card_singleton rootAtom).symm.trans card)
  refine ⟨fin, R, tail.steps, rfl, ?_, rfl, .bookkeeping choice rfl rootRecorded, ?_⟩
  · exact (RawIncidence.p1218_upPrependPiece_remaining _ _ _ _ _ _).trans (tailFinish.trans done)
  · change 1 ≤ ((Finset.univ, {rootAtom}) :: tail.steps).countP
      (fun entry => decide (output.PieceIsThirtyThreeA entry.1 entry.2))
    simpa only [List.countP_cons, notPair, decide_false, Bool.false_eq_true, ite_false, Nat.add_zero,
      tailPair] using positivePair

end
end Boltzmann.Molecule.LabeledMolecule
