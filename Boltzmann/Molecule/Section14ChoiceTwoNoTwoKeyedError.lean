module

public import Boltzmann.Molecule.Section14ChoiceTwoNoTwoKeyed
public import Boltzmann.Molecule.Section14TErrorGeometry
public import Boltzmann.Molecule.Section14RegularizedGoodCount
public import Boltzmann.Molecule.Section14RecordedOperation
public import Boltzmann.Molecule.ActualODeletionNoTwo

/-!
# Section 14.3 Point 5 error operations keyed on NoTwo

Locked source: arXiv:2408.07818v3, Section 14.3 Point 5 and (14.30), printed
pages 169--171, with Proposition 10.4(2) on printed pages 96--97.

The published error operations take one realizing trajectory of the error
molecule: `section14_physical_zero_source_operation` (a rho-zero T source,
through the regularized root-first DOWN chain
`section14RegularizedData_physical_good_tree`) and
`section14_positive_source_operation_after_deletion` (a positive-rho T source,
through the deleted reduction and `physical_choice_two_counted_operation`).
Each consumes that trajectory only through
`reduction.noTwoOvSegments_of_regularContact`, i.e. through NoTwo of the
molecule; the support is built from the supplied presentations.

This module restates the needed chain keyed on `NoTwoOvSegments` of the
original molecule. For the positive-source operation, NoTwo of the error
molecule passes to its T source by the same O-deletion
(`ODeletion.noTwoOvSegments`). Statements are the published ones without the
trajectory, its horizon and its contact certificate; proofs are the published
proofs with that NoTwo supplied. No published statement or proof is changed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.LabeledMolecule
open Classical RetainedFixedTopDisintegration
open scoped NNReal
noncomputable section

section RootFirst

variable (M : LabeledMolecule)
  (uniqueRoot : MoleculeData.HasUniqueRootLabeledOne M)
  (connected : ∀ line : M.data.incidence.Line,
    HardSphere.definition57ExactComponentOfLine M (M.section14RootLine uniqueRoot) =
      HardSphere.definition57ExactComponentOfLine M line)
  (hasAtom : Nonempty M.data.incidence.Atom)

local notation "Boundary" => M.section14RootBoundary uniqueRoot connected hasAtom
local notation "Root" => M.section14RootSegmentFixedTop uniqueRoot connected hasAtom
local notation "rootAtom" => M.section14RootAtom uniqueRoot connected hasAtom

/-- NoTwo-keyed `section14RegularizedData_physical_pair_has_new_fixed_port`:
a literal 33A piece of the regularized input has a fixed port created by
the free cuts following Point 4, from NoTwo of the original molecule. -/
theorem section14RegularizedData_noTwo_pair_has_new_fixed_port
    (noLinks : M.data.incidence.linkCount = 0)
    (noTwo : M.data.incidence.NoTwoOvSegments)
    {S A : Finset (M.section14RegularizedData uniqueRoot connected hasAtom noLinks).incidence.Atom}
    (pair : (M.section14RegularizedData uniqueRoot connected hasAtom noLinks).incidence.PieceIsThirtyThreeA S A) :
    ∃ atom ∈ A, ((M.section14RegularizedData uniqueRoot connected hasAtom noLinks).incidence.newlyFixedPortsAt
      Finset.univ S atom).Nonempty := by
  have markedNoTwo : (Boundary).data.incidence.NoTwoOvSegments := by
    intro a b distinct first second firstA firstB secondA secondB
    change M.data.incidence.SameMaximalOvSegment first second
    have originalMember (edge : M.data.incidence.Edge) (atom : M.data.incidence.Atom)
        (member : atom ∈ (Boundary).data.incidence.segmentAtoms edge) :
        atom ∈ M.data.incidence.segmentAtoms edge := by
      obtain ⟨port, atAtom, same⟩ := ((Boundary).data.incidence.mem_segmentAtoms edge atom).mp member
      exact (M.data.incidence.mem_segmentAtoms edge atom).mpr ⟨port, atAtom, same⟩
    exact noTwo a b distinct first second (originalMember first a firstA)
      (originalMember first b firstB) (originalMember second a secondA) (originalMember second b secondB)
  exact Section14RootSegment.incidence_thirtyThreeA_has_new_fixed_port Root
    (Boundary).wellFormed.linePathWellFormed (Boundary).wellFormed.parentAcyclic
    (M.section14RootSegment_uniqueFixed uniqueRoot connected hasAtom) markedNoTwo
    (Boundary).wellFormed.atomsHaveTwoTopPorts (Boundary).wellFormed.atomsHaveTwoBottomPorts pair

/-- NoTwo-keyed `section14RegularizedData_physical_root_first_steps`: a legal
initial DOWN choice followed by a singleton root cut. -/
theorem section14RegularizedData_noTwo_root_first_steps
    (noLinks : M.data.incidence.linkCount = 0)
    (originalNoTwo : M.data.incidence.NoTwoOvSegments) :
    let output := (M.section14RegularizedData uniqueRoot connected hasAtom noLinks).incidence
    ∃ chosen after : RawIncidence.DownState output,
      output.DownStep output.initialDownState ∅ chosen ∧
      chosen.remaining = Finset.univ ∧
      output.DownStep chosen {rootAtom} after ∧ after.remaining = Finset.univ.erase rootAtom ∧
      output.degreeIn chosen.remaining rootAtom = 3 := by
  let output := (M.section14RegularizedData uniqueRoot connected hasAtom noLinks).incidence
  have path := Section14RootSegment.incidence_linePathWellFormed Root
    (Boundary).wellFormed.linePathWellFormed (Boundary).wellFormed.parentAcyclic
  have acyclic := Section14RootSegment.incidence_parentAcyclic Root (Boundary).wellFormed.parentAcyclic
  have regular := M.section14RegularizedData_isRegular uniqueRoot connected hasAtom noLinks
  have top : output.AtomsHaveTwoTopPorts := (Boundary).wellFormed.atomsHaveTwoTopPorts
  have bottom : output.AtomsHaveTwoBottomPorts := (Boundary).wellFormed.atomsHaveTwoBottomPorts
  have noTwo := M.section14RegularizedData_noTwoOvSegments uniqueRoot connected hasAtom noLinks
    originalNoTwo
  have highest := M.section14RegularizedData_root_highest_three uniqueRoot connected hasAtom noLinks
  have degree : output.degreeIn Finset.univ rootAtom = 3 := (Finset.mem_filter.mp highest.1).2
  let chosen : RawIncidence.DownState output := ⟨Finset.univ, output.ancestorsIn Finset.univ rootAtom, {rootAtom}⟩
  have choice : output.DownStep output.initialDownState ∅ chosen := by
    refine RawIncidence.DownStep.chooseDegThree (M := output)
      (st := output.initialDownState) (n := rootAtom) rfl ?_ highest
    intro atom _
    change output.degreeIn Finset.univ atom ≠ 2
    have bounds := (M.section14RegularizedData_down_boundary uniqueRoot connected hasAtom noLinks).2 atom
    rw [← output.degreeIn_univ_eq_degree path acyclic] at bounds
    rcases bounds with bounds | bounds <;> omega
  have invariant : output.DownInvariant output.initialDownState :=
    ⟨fun x hx => absurd hx (Finset.notMem_empty x), Or.inl ⟨rfl, rfl⟩,
      fun n hn => absurd hn.symm (Finset.singleton_ne_empty n)⟩
  have mono := output.monoDownProperty_initialDownState
    (M.section14RegularizedData_down_boundary uniqueRoot connected hasAtom noLinks).1
  have chosenInv := choice.downInvariant invariant
  have chosenMono := output.monoDownProperty_step path acyclic regular top bottom choice invariant mono
  have lowest : output.IsLowestIn chosen.focus rootAtom := by
    refine ⟨output.mem_ancestorsIn_self (Finset.mem_univ _), ?_⟩
    intro atom member below
    rcases (output.mem_ancestorsIn _ _ _).mp member with ⟨_, equal | above⟩
    · subst atom; exact acyclic.precedes_irrefl _ below
    · exact acyclic.precedes_asymm above below
  have noPair : ¬ (output.degreeIn chosen.remaining rootAtom = 3 ∧
      output.HasDegThreeOvNeighbour chosen.remaining rootAtom) := by
    rintro ⟨rootThree, partner, alive, different, partnerThree, adjacent⟩
    have step := RawIncidence.DownStep.cutPair lowest rootThree alive different partnerThree adjacent
    have shape := output.d122a_downStep_pieceShape path acyclic regular top bottom noTwo
      step chosenInv chosenMono (Finset.insert_nonempty _ _)
    have pair : output.PieceIsThirtyThreeA chosen.remaining {rootAtom, partner} := by
      rcases shape with two | three | four | pair
      · have one := output.card_eq_one_of_pieceIsTwo two
        rw [Finset.card_pair different.symm] at one; omega
      · have one := output.card_eq_one_of_pieceIsThree three
        rw [Finset.card_pair different.symm] at one; omega
      · have one := output.card_eq_one_of_pieceIsFour four
        rw [Finset.card_pair different.symm] at one; omega
      · exact pair
    obtain ⟨atom, _, port, newPort⟩ :=
      M.section14RegularizedData_noTwo_pair_has_new_fixed_port uniqueRoot connected hasAtom noLinks
        originalNoTwo pair
    obtain ⟨_, notFixed, fixed⟩ := (output.mem_newlyFixedPortsAt _ _ _ _).mp newPort
    exact notFixed fixed
  exact ⟨chosen, _, choice, rfl, RawIncidence.DownStep.cutSingle lowest noPair, rfl, degree⟩

end RootFirst

/-- NoTwo-keyed `section14RegularizedData_physical_root_first_recorded_down`:
a complete elementary DOWN record with the original root singleton first and
a positive pair count in that same execution. -/
theorem section14RegularizedData_noTwo_root_first_recorded_down
    (M : LabeledMolecule) (uniqueRoot : MoleculeData.HasUniqueRootLabeledOne M)
    (connected : ∀ line : M.data.incidence.Line,
      HardSphere.definition57ExactComponentOfLine M (M.section14RootLine uniqueRoot) =
        HardSphere.definition57ExactComponentOfLine M line)
    (hasAtom : Nonempty M.data.incidence.Atom) (noLinks : M.data.incidence.linkCount = 0)
    (originalNoTwo : M.data.incidence.NoTwoOvSegments)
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
    M.section14RegularizedData_noTwo_root_first_steps uniqueRoot connected hasAtom noLinks
      originalNoTwo
  have path := Section14RootSegment.incidence_linePathWellFormed root
    boundary.wellFormed.linePathWellFormed boundary.wellFormed.parentAcyclic
  have acyclic := Section14RootSegment.incidence_parentAcyclic root boundary.wellFormed.parentAcyclic
  have regular := M.section14RegularizedData_isRegular uniqueRoot connected hasAtom noLinks
  have top : output.AtomsHaveTwoTopPorts := boundary.wellFormed.atomsHaveTwoTopPorts
  have bottom : output.AtomsHaveTwoBottomPorts := boundary.wellFormed.atomsHaveTwoBottomPorts
  have noTwo := M.section14RegularizedData_noTwoOvSegments uniqueRoot connected hasAtom noLinks
    originalNoTwo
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

/-- NoTwo-keyed `section14RegularizedData_physical_root_first_pair`: the first
pair of the complete root-first execution, after a prefix of three-pieces
starting with the root singleton. -/
theorem section14RegularizedData_noTwo_root_first_pair
    (M : LabeledMolecule) (uniqueRoot : MoleculeData.HasUniqueRootLabeledOne M)
    (connected : ∀ line : M.data.incidence.Line,
      HardSphere.definition57ExactComponentOfLine M (M.section14RootLine uniqueRoot) =
        HardSphere.definition57ExactComponentOfLine M line)
    (hasAtom : Nonempty M.data.incidence.Atom) (noLinks : M.data.incidence.linkCount = 0)
    (originalNoTwo : M.data.incidence.NoTwoOvSegments)
    (positive : 0 < M.data.incidence.recollisionNumber M.wellFormed.bondOrientation Finset.univ) :
    let output := (M.section14RegularizedData uniqueRoot connected hasAtom noLinks).incidence
    let rootAtom := M.section14RootAtom uniqueRoot connected hasAtom
    ∃ (fin current next : RawIncidence.DownState output) (R : output.proposition1217Run)
      (before after : List (Finset output.Atom × Finset output.Atom)) (A : Finset output.Atom),
      R.start = Finset.univ ∧ R.remaining = ∅ ∧
      R.steps = (Finset.univ, {rootAtom}) :: (before ++ (current.remaining, A) :: after) ∧
      output.proposition133DownRecordedRun output.initialDownState ((Finset.univ, {rootAtom}) :: before) current ∧
      output.DownStep current A next ∧ output.proposition133DownRecordedRun next after fin ∧
      output.PieceIsThirtyThreeA current.remaining A ∧
      (∀ entry ∈ (Finset.univ, {rootAtom}) :: before, output.PieceIsThree entry.1 entry.2) ∧
      rootAtom ∉ current.remaining := by
  let output := (M.section14RegularizedData uniqueRoot connected hasAtom noLinks).incidence
  let boundary := M.section14RootBoundary uniqueRoot connected hasAtom
  let root := M.section14RootSegmentFixedTop uniqueRoot connected hasAtom
  let rootAtom := M.section14RootAtom uniqueRoot connected hasAtom
  obtain ⟨fin, R, rest, start, finish, rootFirst, recorded, pairCount⟩ :=
    section14RegularizedData_noTwo_root_first_recorded_down M uniqueRoot connected hasAtom noLinks
      originalNoTwo positive
  have path := Section14RootSegment.incidence_linePathWellFormed root
    boundary.wellFormed.linePathWellFormed boundary.wellFormed.parentAcyclic
  have acyclic := Section14RootSegment.incidence_parentAcyclic root boundary.wellFormed.parentAcyclic
  have regular := M.section14RegularizedData_isRegular uniqueRoot connected hasAtom noLinks
  have top : output.AtomsHaveTwoTopPorts := boundary.wellFormed.atomsHaveTwoTopPorts
  have bottom : output.AtomsHaveTwoBottomPorts := boundary.wellFormed.atomsHaveTwoBottomPorts
  have noTwo := M.section14RegularizedData_noTwoOvSegments uniqueRoot connected hasAtom noLinks
    originalNoTwo
  have invariant : output.DownInvariant output.initialDownState :=
    ⟨fun x hx => absurd hx (Finset.notMem_empty x), Or.inl ⟨rfl, rfl⟩,
      fun n hn => absurd hn.symm (Finset.singleton_ne_empty n)⟩
  have mono := output.monoDownProperty_initialDownState
    (M.section14RegularizedData_down_boundary uniqueRoot connected hasAtom noLinks).1
  have lower : output.AllDegreeAtLeastThree output.initialDownState.remaining := by
    intro atom _
    change 3 ≤ output.degreeIn Finset.univ atom
    have degree := (M.section14RegularizedData_down_boundary uniqueRoot connected hasAtom noLinks).2 atom
    rw [← output.degreeIn_univ_eq_degree path acyclic atom] at degree
    rcases degree with degree | degree <;> omega
  have existsPair : ∃ entry ∈ R.steps, output.PieceIsThirtyThreeA entry.1 entry.2 := by
    obtain ⟨entry, member, pair⟩ := List.countP_pos_iff.mp pairCount
    exact ⟨entry, member, of_decide_eq_true pair⟩
  have noFour : ∀ entry ∈ R.steps, ¬ output.PieceIsFour entry.1 entry.2 := by
    intro entry member
    obtain ⟨current, next, state, occurs⟩ := RawIncidence.section14_recorded_down_occurs recorded entry member
    have excluded := M.section14RegularizedData_down_not_four uniqueRoot connected hasAtom noLinks occurs
    rwa [state] at excluded
  obtain ⟨pre, current, next, A, after, steps, priorRun, pairStep, suffix, pair, threes⟩ :=
    output.section14_down_first_pair path acyclic regular top bottom noTwo recorded invariant mono lower
      noFour existsPair
  cases pre with
  | nil =>
      have equal := congrArg Prod.snd (List.cons.inj (rootFirst.symm.trans steps)).1
      have card := output.card_eq_two_of_pieceIsThirtyThree pair.1
      change ({rootAtom} : Finset output.Atom) = A at equal
      have one : A.card = 1 := (congrArg Finset.card equal).symm.trans (Finset.card_singleton rootAtom)
      omega
  | cons entry before =>
      have equal := (List.cons.inj (rootFirst.symm.trans steps)).1
      have entryEqual : entry = (Finset.univ, {rootAtom}) := equal.symm
      subst entry
      have steps' : R.steps = (Finset.univ, {rootAtom}) :: (before ++ (current.remaining, A) :: after) := steps
      refine ⟨fin, current, next, R, before, after, A, start, finish, steps', priorRun,
        pairStep, suffix, pair, threes, ?_⟩
      have chain := R.chain
      rw [steps'] at chain
      obtain ⟨head, tailChain⟩ := List.isChain_cons.mp chain
      have subset : current.remaining ⊆ Finset.univ \ {rootAtom} :=
        RawIncidence.proposition1217_state_subset_of_mem tailChain
          (fun sa member => R.piece_subset sa (by rw [steps']; exact List.mem_cons_of_mem _ member))
          head (List.mem_append_right _ List.mem_cons_self)
      intro survives
      exact (Finset.mem_sdiff.mp (subset survives)).2 (Finset.mem_singleton_self _)

private theorem recorded_append {M : RawIncidence} {start middle finish : RawIncidence.DownState M}
    {first second : List (Finset M.Atom × Finset M.Atom)}
    (before : M.proposition133DownRecordedRun start first middle)
    (after : M.proposition133DownRecordedRun middle second finish) :
    M.proposition133DownRecordedRun start (first ++ second) finish := by
  induction before with
  | nil _ => exact after
  | bookkeeping step empty _ ih => exact .bookkeeping step empty (ih after)
  | cut step nonempty _ ih => exact .cut step nonempty (ih after)

private theorem regularized_recorded_excluded
    (M : LabeledMolecule) (uniqueRoot : MoleculeData.HasUniqueRootLabeledOne M)
    (connected : ∀ line : M.data.incidence.Line,
      HardSphere.definition57ExactComponentOfLine M (M.section14RootLine uniqueRoot) =
        HardSphere.definition57ExactComponentOfLine M line)
    (hasAtom : Nonempty M.data.incidence.Atom) (noLinks : M.data.incidence.linkCount = 0)
    (noTwo : M.data.incidence.NoTwoOvSegments)
    (R : (M.section14RegularizedData uniqueRoot connected hasAtom noLinks).incidence.proposition1217Run)
    {fin : RawIncidence.DownState (M.section14RegularizedData uniqueRoot connected hasAtom noLinks).incidence}
    (recorded : (M.section14RegularizedData uniqueRoot connected hasAtom noLinks).incidence.proposition133DownRecordedRun
      (M.section14RegularizedData uniqueRoot connected hasAtom noLinks).incidence.initialDownState R.steps fin) :
    let output := (M.section14RegularizedData uniqueRoot connected hasAtom noLinks).incidence
    ∀ entry ∈ R.steps, ¬ output.PieceIsThirtyThreeB entry.1 entry.2 ∧
      ¬ output.PieceIsFour entry.1 entry.2 ∧ ¬ output.PieceIsFortyFour entry.1 entry.2 := by
  intro output entry member
  let boundary := M.section14RootBoundary uniqueRoot connected hasAtom
  let root := M.section14RootSegmentFixedTop uniqueRoot connected hasAtom
  obtain ⟨current, next, state, occurs⟩ := RawIncidence.section14_recorded_down_occurs recorded entry member
  have excluded := M.section14RegularizedData_down_not_four uniqueRoot connected hasAtom noLinks occurs
  have shapes := output.d122a_downRun_pieceShape
    (Section14RootSegment.incidence_linePathWellFormed root
      boundary.wellFormed.linePathWellFormed boundary.wellFormed.parentAcyclic)
    (Section14RootSegment.incidence_parentAcyclic root boundary.wellFormed.parentAcyclic)
    (M.section14RegularizedData_isRegular uniqueRoot connected hasAtom noLinks)
    boundary.wellFormed.atomsHaveTwoTopPorts boundary.wellFormed.atomsHaveTwoBottomPorts
    (M.section14RegularizedData_noTwoOvSegments uniqueRoot connected hasAtom noLinks noTwo)
    (M.section14RegularizedData_down_boundary uniqueRoot connected hasAtom noLinks).1 occurs
    (output.proposition1217_pieceIsElementary_nonempty (R.elementary entry member))
  rw [state] at excluded shapes
  exact ⟨shapes.2.2.2, excluded, shapes.2.2.1⟩

/-- NoTwo-keyed `section14RegularizedData_physical_good_count`: on the copied
regular-contact support of the supplied presentations, a positive-rho input
satisfying NoTwo has a complete elementary execution with at least one good
piece in both near/far subcases. -/
theorem section14RegularizedData_noTwo_good_count
    (M : LabeledMolecule) (uniqueRoot : MoleculeData.HasUniqueRootLabeledOne M)
    (connected : ∀ line : M.data.incidence.Line,
      HardSphere.definition57ExactComponentOfLine M (M.section14RootLine uniqueRoot) =
        HardSphere.definition57ExactComponentOfLine M line)
    (hasAtom : Nonempty M.data.incidence.Atom) (noLinks : M.data.incidence.linkCount = 0)
    {d : ℕ} {epsilon : ℝ}
    (noTwo : M.data.incidence.NoTwoOvSegments)
    (presentations : M.data.incidence.Definition73AtomBranchPresentationFamily)
    (positive : 0 < M.data.incidence.recollisionNumber M.wellFormed.bondOrientation Finset.univ) :
    let output := (M.section14RegularizedData uniqueRoot connected hasAtom noLinks).incidence
    let boundary := M.section14RootBoundary uniqueRoot connected hasAtom
    let root := M.section14RootSegmentFixedTop uniqueRoot connected hasAtom
    let original := fun atom => M.section14RootBoundaryPresentationEquiv uniqueRoot connected hasAtom atom
      (presentations atom)
    let support : Set (RawIncidence.Definition94Variables d output) :=
      Section14RootSegment.stateCopy root ''
        {state : Definition73AllEdgeRealAssociatedVariables d boundary.data.incidence |
          ∀ atom, state ∈ (original atom).definition73RegularContactStateSet epsilon}
    ∃ (R : output.proposition1217Run) (first second : output.Edge),
      R.start = Finset.univ ∧ R.remaining = ∅ ∧
      (∀ entry ∈ R.steps, ¬ output.PieceIsThirtyThreeB entry.1 entry.2 ∧
        ¬ output.PieceIsFour entry.1 entry.2 ∧ ¬ output.PieceIsFortyFour entry.1 entry.2) ∧
      ∀ (links : InitialLinkData output) (layers : LayerData output) (index : Fin 2),
        let ctx : RawIncidence.GoodnessContext d output := ⟨epsilon,
          support ∩ RawIncidence.nearFarCases d output epsilon first second index, links, layers⟩
        1 ≤ ctx.goodCount (output.section14RecordedPieces R.steps) := by
  intro output boundary root original support
  obtain ⟨fin, current, next, R, before, after, A, start, finish, steps,
    priorRun, pairStep, suffix, pair, threes, rootRemoved⟩ :=
    section14RegularizedData_noTwo_root_first_pair M uniqueRoot connected hasAtom noLinks
      noTwo positive
  have boundaryNoTwo : boundary.data.incidence.NoTwoOvSegments := by
    intro a b distinct first second firstA firstB secondA secondB
    change M.data.incidence.SameMaximalOvSegment first second
    have oldMember (edge : M.data.incidence.Edge) (atom : M.data.incidence.Atom)
        (member : atom ∈ boundary.data.incidence.segmentAtoms edge) :
        atom ∈ M.data.incidence.segmentAtoms edge := by
      obtain ⟨port, atAtom, same⟩ := (boundary.data.incidence.mem_segmentAtoms edge atom).mp member
      exact (M.data.incidence.mem_segmentAtoms edge atom).mpr ⟨port, atAtom, same⟩
    exact noTwo a b distinct first second (oldMember first a firstA) (oldMember first b firstB)
      (oldMember second a secondA) (oldMember second b secondB)
  obtain ⟨rootPort, rootOwner, rootSide, rootEdge⟩ :=
    (M.data.incidence.edgeAtAtomOnSide_iff _ _ _).mp
      (M.section14RootAtom_spec uniqueRoot connected hasAtom).1
  have rootOwnerBoundary : boundary.data.incidence.portAtom rootPort =
      M.section14RootAtom uniqueRoot connected hasAtom := rootOwner
  have atRoot : boundary.data.incidence.portEdge rootPort = root.1.1 :=
    rootEdge.trans (M.section14RootBoundary_root_top uniqueRoot connected hasAtom).symm
  have rootRun : output.proposition133DownRecordedRun output.initialDownState
      ((Finset.univ, {boundary.data.incidence.portAtom rootPort}) :: before) current := by
    rw [rootOwnerBoundary]; exact priorRun
  have rootThrees : ∀ entry ∈ (Finset.univ, {boundary.data.incidence.portAtom rootPort}) :: before,
      output.PieceIsThree entry.1 entry.2 := by rw [rootOwnerBoundary]; exact threes
  have rootAbsent : boundary.data.incidence.portAtom rootPort ∉ current.remaining := by
    rw [rootOwnerBoundary]; exact rootRemoved
  have record : R.steps = ((Finset.univ, {boundary.data.incidence.portAtom rootPort}) :: before) ++
      (current.remaining, A) :: after := by rw [rootOwnerBoundary]; exact steps
  obtain ⟨first, second, good⟩ := Section14RootSegment.incidence_root_first_good_count root
    boundary.wellFormed.linePathWellFormed boundary.wellFormed.parentAcyclic
    (M.section14RootSegment_uniqueFixed uniqueRoot connected hasAtom) boundaryNoTwo
    boundary.wellFormed.atomsHaveTwoTopPorts boundary.wellFormed.atomsHaveTwoBottomPorts
    rootPort atRoot rootSide R record rootRun rootThrees rootAbsent pair epsilon original (d := d)
  refine ⟨R, first, second, start, finish, ?_, good⟩
  have pairNonempty : A.Nonempty := Finset.card_pos.mp (by
    have two := output.card_eq_two_of_pieceIsThirtyThree pair.1
    omega)
  have recorded : output.proposition133DownRecordedRun output.initialDownState R.steps fin := by
    rw [steps]
    exact recorded_append priorRun (.cut pairStep pairNonempty suffix)
  exact regularized_recorded_excluded M uniqueRoot connected hasAtom noLinks noTwo R recorded

private theorem recorded_shapes {M : RawIncidence}
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic) (regular : M.IsRegular)
    (R : M.proposition1217Run)
    (excluded : ∀ entry ∈ R.steps, ¬ M.PieceIsThirtyThreeB entry.1 entry.2 ∧
      ¬ M.PieceIsFour entry.1 entry.2 ∧ ¬ M.PieceIsFortyFour entry.1 entry.2) :
    ∀ X ∈ M.section14RecordedPieces R.steps, X.IsElementary ∧
      ¬ X.IsThirtyThreeB ∧ ¬ X.IsFour ∧ ¬ X.IsFortyFour := by
  rintro X member
  change X ∈ R.steps.map (fun entry =>
    (RawIncidence.CutComponent.remainderOf M entry.1).piece entry.2) at member
  obtain ⟨entry, inSteps, rfl⟩ := List.mem_map.mp member
  have forbidden := excluded entry inSteps
  rw [RawIncidence.CutComponent.piece_remainderOf_isElementary_iff M path acyclic regular,
    RawIncidence.CutComponent.piece_remainderOf_isThirtyThreeB_iff M path acyclic regular,
    RawIncidence.CutComponent.piece_remainderOf_isFour_iff M path acyclic regular,
    RawIncidence.CutComponent.piece_remainderOf_isFortyFour_iff M path acyclic regular]
  exact ⟨R.elementary entry inSteps, forbidden⟩

/-- NoTwo-keyed `section14RegularizedData_physical_good_tree`: a positive-rho
input satisfying NoTwo yields the actual legal two-case operation tree, with
elementary shapes and a good piece on every subcase of its copied
regular-contact support. -/
theorem section14RegularizedData_noTwo_good_tree
    (M : LabeledMolecule) (uniqueRoot : MoleculeData.HasUniqueRootLabeledOne M)
    (connected : ∀ line : M.data.incidence.Line,
      HardSphere.definition57ExactComponentOfLine M (M.section14RootLine uniqueRoot) =
        HardSphere.definition57ExactComponentOfLine M line)
    (hasAtom : Nonempty M.data.incidence.Atom) (noLinks : M.data.incidence.linkCount = 0)
    {d : ℕ} {epsilon : ℝ}
    (noTwo : M.data.incidence.NoTwoOvSegments)
    (presentations : M.data.incidence.Definition73AtomBranchPresentationFamily)
    (positive : 0 < M.data.incidence.recollisionNumber M.wellFormed.bondOrientation Finset.univ) :
    let output := (M.section14RegularizedData uniqueRoot connected hasAtom noLinks).incidence
    let boundary := M.section14RootBoundary uniqueRoot connected hasAtom
    let root := M.section14RootSegmentFixedTop uniqueRoot connected hasAtom
    let original := fun atom => M.section14RootBoundaryPresentationEquiv uniqueRoot connected hasAtom atom
      (presentations atom)
    let support : Set (RawIncidence.Definition94Variables d output) :=
      Section14RootSegment.stateCopy root ''
        {state : Definition73AllEdgeRealAssociatedVariables d boundary.data.incidence |
          ∀ atom, state ∈ (original atom).definition73RegularContactStateSet epsilon}
    ∃ (R : output.proposition1217Run) (first second : output.Edge),
      R.start = Finset.univ ∧ R.remaining = ∅ ∧
      ∀ (links : InitialLinkData output) (layers : LayerData output),
        let tree := RawIncidence.prop122FourTree d output epsilon first second (R.steps.map Prod.snd)
        tree.subCases = 2 ∧ ∀ branch : RawIncidence.OperationTree.Branch tree,
          branch.Legal (RawIncidence.baseState output support) ∧
          (branch.run (RawIncidence.baseState output support)).molecule = output.section14RecordedPieces R.steps ∧
          (∀ X ∈ (branch.run (RawIncidence.baseState output support)).molecule,
            X.IsElementary ∧ ¬ X.IsThirtyThreeB ∧ ¬ X.IsFour ∧ ¬ X.IsFortyFour) ∧
          1 ≤ (RawIncidence.GoodnessContext.mk epsilon
            (branch.run (RawIncidence.baseState output support)).restriction links layers).goodCount
            (branch.run (RawIncidence.baseState output support)).molecule := by
  intro output boundary root original support
  obtain ⟨R, first, second, start, finish, excluded, good⟩ :=
    section14RegularizedData_noTwo_good_count (d := d) (epsilon := epsilon) M uniqueRoot connected
      hasAtom noLinks noTwo presentations positive
  have nonempty : (Finset.univ : Finset output.Atom).Nonempty := by
    obtain ⟨atom⟩ := hasAtom
    exact ⟨atom, Finset.mem_univ _⟩
  have shapes := recorded_shapes
    (Section14RootSegment.incidence_linePathWellFormed root
      boundary.wellFormed.linePathWellFormed boundary.wellFormed.parentAcyclic)
    (Section14RootSegment.incidence_parentAcyclic root boundary.wellFormed.parentAcyclic)
    (M.section14RegularizedData_isRegular uniqueRoot connected hasAtom noLinks) R excluded
  refine ⟨R, first, second, start, finish, ?_⟩
  intro links layers tree
  obtain ⟨cases, branches⟩ := output.section14_recorded_split_operation R start finish nonempty
    epsilon support first second links layers (good links layers)
  refine ⟨cases, fun branch => ?_⟩
  obtain ⟨legal, exactRecord, count⟩ := branches branch
  exact ⟨legal, exactRecord, exactRecord.symm ▸ shapes, count⟩

end
end Boltzmann.Molecule.LabeledMolecule

namespace Boltzmann.Molecule.ExactDefinition320TErrorGeneration
open Classical HardSphere RawIncidence LabeledMolecule
open scoped NNReal
noncomputable section

private theorem unit_gain (cap : ℕ) : (1 : ℝ) / (10 * (cap : ℝ)) ≤ 1 := by
  by_cases zero : cap = 0
  · simp [zero]
  have one : (1 : ℝ) ≤ cap := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr zero
  apply (div_le_iff₀ (by positivity : 0 < 10 * (cap : ℝ))).mpr
  nlinarith

/-- NoTwo-keyed `section14_physical_zero_source_operation`: an exact error
input over a rho-zero T source whose error molecule satisfies NoTwo has a
legal two-case operation with elementary, nonexceptional outputs and the
printed (14.30) gain, on the copied regular-contact support of the supplied
presentations. -/
theorem section14_noTwo_zero_source_operation
    {p : MoleculeData.Definition320TParameters} {M : LabeledMolecule}
    (generation : ExactDefinition320TErrorGeneration p M)
    (sourceZero : generation.source.data.incidence.recollisionNumber
      generation.source.wellFormed.bondOrientation Finset.univ = 0)
    {d : ℕ} {epsilon : ℝ}
    (noTwo : M.data.incidence.NoTwoOvSegments)
    (presentations : M.data.incidence.Definition73AtomBranchPresentationFamily) :
    let uniqueRoot := generation.section14_unique_root
    let connected := generation.section14_connected
    let hasAtom := generation.section14_data.1
    let noLinks := generation.section14_data.2.1
    let data := M.section14RegularizedData uniqueRoot connected hasAtom noLinks
    let boundary := M.section14RootBoundary uniqueRoot connected hasAtom
    let root := M.section14RootSegmentFixedTop uniqueRoot connected hasAtom
    let original := fun atom => M.section14RootBoundaryPresentationEquiv uniqueRoot connected hasAtom atom
      (presentations atom)
    let support : Set (Definition94Variables d data.incidence) := Section14RootSegment.stateCopy root ''
      {state : Definition73AllEdgeRealAssociatedVariables d boundary.data.incidence |
        ∀ atom, state ∈ (original atom).definition73RegularContactStateSet epsilon}
    ∃ tree : OperationTree data.incidence (Definition94Variables d data.incidence),
      tree.subCases = 2 ∧ ∀ branch : OperationTree.Branch tree,
        branch.Legal (baseState data.incidence support) ∧
        (∀ X ∈ (branch.run (baseState data.incidence support)).molecule,
          X.IsElementary ∧ ¬ X.IsThirtyThreeB ∧ ¬ X.IsFour ∧ ¬ X.IsFortyFour) ∧
        (M.data.incidence.recollisionNumber M.wellFormed.bondOrientation Finset.univ : ℝ) /
          (10 * (p.recollisionCap : ℝ)) ≤
          ((GoodnessContext.mk epsilon (branch.run (baseState data.incidence support)).restriction
            data.links data.layers).goodCount (branch.run (baseState data.incidence support)).molecule : ℝ) := by
  intro uniqueRoot connected hasAtom noLinks data boundary root original support
  have rho : M.data.incidence.recollisionNumber M.wellFormed.bondOrientation Finset.univ = 1 := by
    rw [generation.section14_data.2.2.2, sourceZero, zero_add]
  obtain ⟨R, first, second, _, _, good⟩ :=
    section14RegularizedData_noTwo_good_tree (d := d) (epsilon := epsilon) M uniqueRoot connected
      hasAtom noLinks noTwo presentations (rho ▸ (by decide : (0 : ℤ) < 1))
  let tree := prop122FourTree d data.incidence epsilon first second (R.steps.map Prod.snd)
  obtain ⟨cases, branches⟩ := good data.links data.layers
  refine ⟨tree, cases, fun branch => ?_⟩
  obtain ⟨legal, _, shapes, count⟩ := branches branch
  refine ⟨legal, shapes, ?_⟩
  have realCount : (1 : ℝ) ≤ ((GoodnessContext.mk epsilon
      (branch.run (baseState data.incidence support)).restriction data.links data.layers).goodCount
      (branch.run (baseState data.incidence support)).molecule : ℝ) := by exact_mod_cast count
  rw [rho, Int.cast_one]
  exact (unit_gain p.recollisionCap).trans realCount

private theorem positive_source_nonempty
    {p : MoleculeData.Definition320TParameters} {M : LabeledMolecule}
    (g : ExactDefinition320TErrorGeneration p M)
    (positive : 0 < g.source.data.incidence.recollisionNumber g.source.wellFormed.bondOrientation Finset.univ) :
    Nonempty g.source.data.incidence.Atom := by
  have rho := section14_connected_rho_card g.source _ (section14_exact_T_connected g.source_isExactT)
  have lines : 0 < Fintype.card g.source.data.incidence.Line :=
    Fintype.card_pos_iff.mpr ⟨g.source.section14RootLine g.source_isExactT.2.2.2.1⟩
  have atoms : 0 < g.source.data.incidence.atomCount := by
    simp only [Identity.card] at lines
    omega
  apply Fintype.card_pos_iff.mp
  simpa only [Identity.card] using atoms

private theorem error_gain (rho : ℤ) (cap count : ℕ)
    (positive : 0 < rho) (bound : rho ≤ (cap : ℤ) * count) :
    ((rho + 1 : ℤ) : ℝ) / (10 * (cap : ℝ)) ≤ count := by
  by_cases zero : cap = 0
  · simp [zero]
  have capPositive : 0 < (cap : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero zero
  have one : (1 : ℝ) ≤ rho := by exact_mod_cast positive
  have upper : (rho : ℝ) ≤ (cap : ℝ) * count := by exact_mod_cast bound
  apply (div_le_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 10) capPositive)).mpr
  push_cast
  nlinarith

/-- NoTwo-keyed `section14_positive_source_operation_after_deletion`: NoTwo of
the error molecule passes to its T source by the SAME O-deletion, and the
NoTwo-keyed counted Choice 2 tree on that source pays the printed error
rho/(10 Gamma), on the copied regular-contact support of the source's
supplied presentations. -/
theorem section14_noTwo_positive_source_operation_after_deletion
    {p : MoleculeData.Definition320TParameters} {M : LabeledMolecule}
    (g : ExactDefinition320TErrorGeneration p M)
    (positive : 0 < g.source.data.incidence.recollisionNumber g.source.wellFormed.bondOrientation Finset.univ)
    {d : ℕ} {epsilon : ℝ}
    (noTwo : M.data.incidence.NoTwoOvSegments)
    (sourcePresentations : g.source.data.incidence.Definition73AtomBranchPresentationFamily) :
    let S := g.source
    let member := g.source_isExactT
    let hasAtom := positive_source_nonempty g positive
    let data := S.section14RegularizedData member.2.2.2.1 (section14_exact_T_connected member) hasAtom member.2.2.1
    let boundary := S.section14RootBoundary member.2.2.2.1 (section14_exact_T_connected member) hasAtom
    let root := S.section14RootSegmentFixedTop member.2.2.2.1 (section14_exact_T_connected member) hasAtom
    let original := fun atom => S.section14RootBoundaryPresentationEquiv member.2.2.2.1
      (section14_exact_T_connected member) hasAtom atom (sourcePresentations atom)
    let support : Set (Definition94Variables d data.incidence) := Section14RootSegment.stateCopy root ''
      {state : Definition73AllEdgeRealAssociatedVariables d boundary.data.incidence |
        ∀ atom, state ∈ (original atom).definition73RegularContactStateSet epsilon}
    ∃ tree : OperationTree data.incidence (Definition94Variables d data.incidence),
      tree.subCases ≤ 2 ^ Fintype.card S.data.incidence.Atom ∧
      ∀ branch : OperationTree.Branch tree,
        branch.Legal (baseState data.incidence support) ∧
        (∀ X ∈ (branch.run (baseState data.incidence support)).molecule,
          X.IsElementary ∧ ¬ X.IsThirtyThreeB ∧ ¬ X.IsFour ∧ ¬ X.IsFortyFour) ∧
        (M.data.incidence.recollisionNumber M.wellFormed.bondOrientation Finset.univ : ℝ) /
          (10 * (p.recollisionCap : ℝ)) ≤
          ((GoodnessContext.mk epsilon (branch.run (baseState data.incidence support)).restriction
            data.links data.layers).goodCount (branch.run (baseState data.incidence support)).molecule : ℝ) := by
  intro S member hasAtom data boundary root original support
  let Q := {cluster : S.data.ExactLayerCluster S.data.layers.bounds.top //
    0 < S.data.exactLayerClusterRecollisionNumber S.wellFormed S.data.layers.bounds.top cluster}
  obtain ⟨tree, cases, branches⟩ :=
    Section14ClusterPieces.noTwo_choice_two_counted_operation (d := d) (epsilon := epsilon) S member
      hasAtom (g.created.creation.noTwoOvSegments noTwo) sourcePresentations
  refine ⟨tree, cases, fun branch => ?_⟩
  obtain ⟨legal, shapes, count⟩ := branches branch
  refine ⟨legal, shapes, ?_⟩
  have rhoBound := section14_exactT_rho_le_cap_mul_cyclic_clusters S member
  have card : Fintype.card Q = (Finset.univ.filter fun cluster : S.data.ExactLayerCluster S.data.layers.bounds.top =>
      0 < S.data.exactLayerClusterRecollisionNumber S.wellFormed S.data.layers.bounds.top cluster).card :=
    Fintype.card_subtype _
  rw [← card] at rhoBound
  have castCount : (Fintype.card Q : ℤ) ≤
      ((GoodnessContext.mk epsilon (branch.run (baseState data.incidence support)).restriction
        data.links data.layers).goodCount (branch.run (baseState data.incidence support)).molecule : ℤ) := by
    exact_mod_cast count
  rw [g.section14_data.2.2.2]
  exact error_gain _ _ _ positive (rhoBound.trans (mul_le_mul_of_nonneg_left castCount (by positivity)))

end
end Boltzmann.Molecule.ExactDefinition320TErrorGeneration
