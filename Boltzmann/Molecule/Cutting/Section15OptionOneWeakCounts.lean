module

public import Boltzmann.Molecule.Cutting.Section15OptionOneChronology
public import Boltzmann.Molecule.Cutting.Section15TransSigmaState
public import Boltzmann.Molecule.Cutting.Section15TransFinalShapes
public import Boltzmann.Molecule.Cutting.ToyTwoConnFour

/-!
# Option 1: actual UP exceptional-atom accounting

Locked source: arXiv:2408.07818v3, Proposition 15.10(1), page 185.
All counts and exceptional atoms refer to the same legal recorded UP run.
The exact identity is derived from sigma conservation and original bond
rank, not supplied as a numerical hypothesis. Physical goodness is not
asserted here. The full, connected working-carrier hypotheses are explicit.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence
noncomputable section
open Classical
variable {M : RawIncidence}

/-- Atoms cut in the actual non-three outputs, with repetitions removed.
Disjointness of legal cuts is proved separately, not encoded in this set. -/
def section15OptionOneExceptionalAtoms (M : RawIncidence) :
    List (UpState M × Finset M.Atom) → Finset M.Atom
  | [] => ∅
  | entry :: steps => (if M.PieceIsThree entry.1.remaining entry.2 then ∅ else entry.2) ∪
      M.section15OptionOneExceptionalAtoms steps

theorem mem_section15OptionOneExceptionalAtoms
    {steps : List (UpState M × Finset M.Atom)} {a : M.Atom} :
    a ∈ M.section15OptionOneExceptionalAtoms steps ↔
      ∃ entry ∈ steps, a ∈ entry.2 ∧ ¬ M.PieceIsThree entry.1.remaining entry.2 := by
  induction steps with
  | nil => simp [section15OptionOneExceptionalAtoms]
  | cons entry steps ih =>
    simp only [section15OptionOneExceptionalAtoms, Finset.mem_union, ih, List.mem_cons]
    by_cases three : M.PieceIsThree entry.1.remaining entry.2 <;> simp [three]

theorem section15OptionOneExceptionalAtoms_card_le
    (steps : List (UpState M × Finset M.Atom))
    (shapes : ∀ entry ∈ steps, entry.2.Nonempty →
      M.PieceIsTwo entry.1.remaining entry.2 ∨ M.PieceIsThree entry.1.remaining entry.2 ∨
      M.PieceIsFour entry.1.remaining entry.2 ∨ M.PieceIsThirtyThreeA entry.1.remaining entry.2) :
    (M.section15OptionOneExceptionalAtoms steps).card ≤
      M.toyUpCount M.PieceIsTwo steps + 2 * M.toyUpCount M.PieceIsThirtyThree steps +
        M.toyUpCount M.PieceIsFour steps := by
  induction steps with
  | nil => simp [section15OptionOneExceptionalAtoms, toyUpCount]
  | cons entry steps ih =>
    have tail := ih (fun e member => shapes e (List.mem_cons_of_mem _ member))
    have union := Finset.card_union_le
      (if M.PieceIsThree entry.1.remaining entry.2 then ∅ else entry.2)
      (M.section15OptionOneExceptionalAtoms steps)
    have localBound : (if M.PieceIsThree entry.1.remaining entry.2 then ∅ else entry.2).card ≤
        (if M.PieceIsTwo entry.1.remaining entry.2 then 1 else 0) +
        2 * (if M.PieceIsThirtyThree entry.1.remaining entry.2 then 1 else 0) +
        (if M.PieceIsFour entry.1.remaining entry.2 then 1 else 0) := by
      by_cases three : M.PieceIsThree entry.1.remaining entry.2
      · simp [three]
      rw [ite_eq_right three]
      by_cases nonempty : entry.2.Nonempty
      · rcases shapes entry (List.mem_cons_self ..) nonempty with two | impossible | four | pair
        · have card := M.card_eq_one_of_pieceIsTwo two
          simp only [two, ite_true, card]
          omega
        · exact (three impossible).elim
        · have card := M.card_eq_one_of_pieceIsFour four
          simp only [four, ite_true, card]
          omega
        · have card := M.card_eq_two_of_pieceIsThirtyThree pair.1
          simp only [pair.1, ite_true, card]
          omega
      · simp [Finset.not_nonempty_iff_eq_empty.mp nonempty]
    rcases entry with ⟨st, cut⟩
    dsimp only at localBound union
    simp only [section15OptionOneExceptionalAtoms, toyUpCount_cons]
    omega

/-- Any original atom outside the explicitly counted exception set is
cut by a genuine three singleton, at its unique recorded position. -/
theorem ToyUpRun.section15_three_of_not_exceptional
    {fin : UpState M} {steps : List (UpState M × Finset M.Atom)}
    (run : M.ToyUpRun M.initialUpState steps fin) (done : fin.remaining = ∅)
    {a : M.Atom} (ordinary : a ∉ M.section15OptionOneExceptionalAtoms steps) :
    ∃ entry ∈ steps, entry.2 = {a} ∧ M.PieceIsThree entry.1.remaining entry.2 := by
  obtain ⟨entry, member, contains⟩ := run.section15_cut_cover (Finset.mem_univ a)
    (by rw [done]; exact Finset.notMem_empty _)
  have three : M.PieceIsThree entry.1.remaining entry.2 := by
    by_contra notThree
    exact ordinary (mem_section15OptionOneExceptionalAtoms.mpr ⟨entry, member, contains, notThree⟩)
  have singleton : entry.2 = {a} := Finset.card_eq_one.mp
    (M.card_eq_one_of_pieceIsThree three) |>.choose_spec
      |> fun equal => by
        have atomEqual := Finset.mem_singleton.mp (equal ▸ contains)
        simpa only [atomEqual] using equal
  exact ⟨entry, member, singleton, three⟩

/-- Along this actual UP run every pair has the A-subtype; parallel bond
identity is retained by the existing local UP shape theorem. -/
theorem ToyUpRun.section15_pair_count_eq_a_count
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (allC : M.IsCMolecule) (top : M.AtomsHaveTwoTopPorts)
    (bottom : M.AtomsHaveTwoBottomPorts) (noTwo : M.NoTwoOvSegments)
    {st fin : UpState M} {steps : List (UpState M × Finset M.Atom)}
    (run : M.ToyUpRun st steps fin) (inv : M.UpInvariant st) (mono : M.MonoProperty st) :
    M.toyUpCount M.PieceIsThirtyThree steps = M.toyUpCount M.PieceIsThirtyThreeA steps := by
  unfold toyUpCount
  congr 1
  apply List.filter_congr
  intro entry member
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  constructor
  · intro pair
    have card := M.card_eq_two_of_pieceIsThirtyThree pair
    have nonempty : entry.2.Nonempty := Finset.card_pos.mp (by omega)
    rcases run.section15_piece_shapes path acyclic allC top bottom noTwo inv mono
      entry member nonempty with two | three | four | pairA
    · have := M.card_eq_one_of_pieceIsTwo two; omega
    · have := M.card_eq_one_of_pieceIsThree three; omega
    · have := M.card_eq_one_of_pieceIsFour four; omega
    · exact pairA
  · exact And.left

/-- The paper's exact two-plus-pair identity on the actual full connected
working carrier. Its rank is the literal original-bond recollision number. -/
theorem ToyUpRun.section15_two_add_pair_eq_rank
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (allC : M.IsCMolecule) (top : M.AtomsHaveTwoTopPorts)
    (bottom : M.AtomsHaveTwoBottomPorts) (noTwo : M.NoTwoOvSegments)
    (full : M.IsFull) (connected : (M.bondSimpleGraph Finset.univ).Preconnected)
    (nonempty : (Finset.univ : Finset M.Atom).Nonempty)
    {fin : UpState M} {steps : List (UpState M × Finset M.Atom)}
    (run : M.ToyUpRun M.initialUpState steps fin) (done : fin.remaining = ∅) :
    (M.toyUpCount M.PieceIsTwo steps : ℤ) + M.toyUpCount M.PieceIsThirtyThree steps =
      M.recollisionNumber path.bondOrientation Finset.univ := by
  have noTop : M.NoCTopFixedEnd := fun p _ _ => M.isFull_iff_no_fixedEnd.mp full _
  have four := (M.toyUp_four_count path acyclic allC top bottom
    (M.toy_isOvConnected_of_bond_preconnected path allC connected) nonempty noTop run done).2.mpr full
  have sigma := M.toyUp_complete_sigma_identity path acyclic allC top bottom noTwo noTop run done
  have initial := M.section15BaseSigma_initial path acyclic allC top bottom full Finset.univ
  have restored : M.section15RestoredBaseState Finset.univ Finset.univ = Finset.univ := by ext a; simp
  simp only [section15BaseSigma, restored, Finset.sdiff_self, M.toySigma_empty, sub_zero] at initial
  have components := M.toy_bondComponentNumber_eq_one nonempty connected
  rw [four, initial] at sigma
  simp only [recollisionNumber, components]
  omega

/-- The exceptional original atoms occupy at most `2 rho + 1` positions.
No assumption about weak marks or good physical molecules is used. -/
theorem ToyUpRun.section15_exceptional_card_le_rank
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (allC : M.IsCMolecule) (top : M.AtomsHaveTwoTopPorts)
    (bottom : M.AtomsHaveTwoBottomPorts) (noTwo : M.NoTwoOvSegments)
    (full : M.IsFull) (connected : (M.bondSimpleGraph Finset.univ).Preconnected)
    (nonempty : (Finset.univ : Finset M.Atom).Nonempty)
    {fin : UpState M} {steps : List (UpState M × Finset M.Atom)}
    (run : M.ToyUpRun M.initialUpState steps fin) (done : fin.remaining = ∅) :
    ((M.section15OptionOneExceptionalAtoms steps).card : ℤ) ≤
      2 * M.recollisionNumber path.bondOrientation Finset.univ + 1 := by
  have noTop : M.NoCTopFixedEnd := fun p _ _ => M.isFull_iff_no_fixedEnd.mp full _
  have shapes := run.section15_piece_shapes path acyclic allC top bottom noTwo
    M.toyUp_initial_invariant (M.monoProperty_initialUpState noTop)
  have bound := M.section15OptionOneExceptionalAtoms_card_le steps shapes
  have count := run.section15_two_add_pair_eq_rank path acyclic allC top bottom noTwo
    full connected nonempty done
  have four := (M.toyUp_four_count path acyclic allC top bottom
    (M.toy_isOvConnected_of_bond_preconnected path allC connected) nonempty noTop run done).2.mpr full
  omega

end
end Boltzmann.Molecule.RawIncidence
