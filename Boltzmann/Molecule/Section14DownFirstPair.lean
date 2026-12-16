module

public import Boltzmann.Molecule.Section14RegularizedRecordedDown

/-!
# The first actual pair is preceded only by degree-three singleton cuts

This identifies the priorRun used in Section 14 Point 5's fixed-end creator
argument. The existing degree lower-bound propagation rules out a two-piece
before the first pair, and the actual no-four result rules out four-pieces.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence
open Classical
noncomputable section

/-- Locate the first pair in the same chronological DOWN recording. Every
previous nonempty cut is a three-piece, and the remaining priorRun and suffix
are literal recordings of this execution. -/
theorem section14_down_first_pair (M : RawIncidence)
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic) (regular : M.IsRegular)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts) (noTwo : M.NoTwoOvSegments)
    {st fin : DownState M} {steps : List (Finset M.Atom × Finset M.Atom)}
    (run : M.proposition133DownRecordedRun st steps fin) :
    M.DownInvariant st → M.MonoDownProperty st → M.AllDegreeAtLeastThree st.remaining →
    (∀ entry ∈ steps, ¬ M.PieceIsFour entry.1 entry.2) →
    (∃ entry ∈ steps, M.PieceIsThirtyThreeA entry.1 entry.2) →
    ∃ (pre : List (Finset M.Atom × Finset M.Atom)) (current next : DownState M)
      (A : Finset M.Atom) (post : List (Finset M.Atom × Finset M.Atom)),
      steps = pre ++ (current.remaining, A) :: post ∧
      M.proposition133DownRecordedRun st pre current ∧ M.DownStep current A next ∧
      M.proposition133DownRecordedRun next post fin ∧ M.PieceIsThirtyThreeA current.remaining A ∧
      ∀ entry ∈ pre, M.PieceIsThree entry.1 entry.2 := by
  induction run with
  | nil st =>
      intro _ _ _ _ existsPair
      obtain ⟨entry, member, _⟩ := existsPair
      exact False.elim (List.not_mem_nil member)
  | @bookkeeping st next fin B steps step empty tail ih =>
      intro invariant mono lower noFour existsPair
      have nextLower := M.downAllDegreeAtLeastThree_of_step path acyclic regular top bottom noTwo
        step invariant lower (by rw [empty, Finset.card_empty]; omega)
      obtain ⟨pre, current, after, A, post, equality, priorRun, pairStep, suffix, pair, threes⟩ :=
        ih (step.downInvariant invariant)
          (M.monoDownProperty_step path acyclic regular top bottom step invariant mono)
          nextLower noFour existsPair
      exact ⟨pre, current, after, A, post, equality, .bookkeeping step empty priorRun,
        pairStep, suffix, pair, threes⟩
  | @cut st next fin B steps step nonempty tail ih =>
      intro invariant mono lower noFour existsPair
      by_cases pair : M.PieceIsThirtyThreeA st.remaining B
      · exact ⟨[], st, next, B, steps, rfl, .nil st, step, tail, pair,
          fun _ member => False.elim (List.not_mem_nil member)⟩
      · have three : M.PieceIsThree st.remaining B := by
          rcases M.d122a_downStep_pieceShape path acyclic regular top bottom noTwo
            step invariant mono nonempty with two | three | four | pair'
          · obtain ⟨atom, equal, degree, _⟩ := two
            have member : atom ∈ B := by rw [equal]; exact Finset.mem_singleton_self _
            have low := lower atom (M.downMem_remaining_of_mem_cut step invariant member)
            rw [M.pieceDegree_eq_degreeIn path regular member] at degree
            omega
          · exact three
          · exact False.elim (noFour _ List.mem_cons_self four)
          · exact False.elim (pair pair')
        have nextLower := M.downAllDegreeAtLeastThree_of_step path acyclic regular top bottom noTwo
          step invariant lower (by rw [M.card_eq_one_of_pieceIsThree three])
        have tailPair : ∃ entry ∈ steps, M.PieceIsThirtyThreeA entry.1 entry.2 := by
          obtain ⟨entry, member, shape⟩ := existsPair
          rcases List.mem_cons.mp member with rfl | member
          · exact False.elim (pair shape)
          · exact ⟨entry, member, shape⟩
        obtain ⟨pre, current, after, A, post, equality, priorRun, pairStep, suffix, shape, threes⟩ :=
          ih (step.downInvariant invariant)
            (M.monoDownProperty_step path acyclic regular top bottom step invariant mono)
            nextLower (fun entry member => noFour entry (List.mem_cons_of_mem _ member)) tailPair
        refine ⟨(st.remaining, B) :: pre, current, after, A, post, ?_,
          .cut step nonempty priorRun, pairStep, suffix, shape, ?_⟩
        · rw [equality]; rfl
        · intro entry member
          rcases List.mem_cons.mp member with rfl | member
          · exact three
          · exact threes entry member

end
end Boltzmann.Molecule.RawIncidence

namespace Boltzmann.Molecule.LabeledMolecule
open Classical RetainedFixedTopDisintegration
open scoped NNReal
noncomputable section

/-- The actual positive-rho paper input has a first 33A step with a literal
priorRun of three-pieces and a newly fixed port. All witnesses belong to the
same complete recorded execution. -/
theorem section14RegularizedData_physical_first_pair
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
    ∃ (fin current next : RawIncidence.DownState output) (R : output.proposition1217Run)
      (pre post : List (Finset output.Atom × Finset output.Atom)) (A : Finset output.Atom),
      R.start = Finset.univ ∧ R.remaining = ∅ ∧
      R.steps = pre ++ (current.remaining, A) :: post ∧
      output.proposition133DownRecordedRun output.initialDownState pre current ∧
      output.DownStep current A next ∧ output.proposition133DownRecordedRun next post fin ∧
      output.PieceIsThirtyThreeA current.remaining A ∧
      (∀ entry ∈ pre, output.PieceIsThree entry.1 entry.2) ∧
      ∃ atom ∈ A, (output.newlyFixedPortsAt Finset.univ current.remaining atom).Nonempty := by
  let output := (M.section14RegularizedData uniqueRoot connected hasAtom noLinks).incidence
  let boundary := M.section14RootBoundary uniqueRoot connected hasAtom
  let root := M.section14RootSegmentFixedTop uniqueRoot connected hasAtom
  obtain ⟨fin, R, start, finish, recorded, pairCount, properties⟩ :=
    M.section14RegularizedData_physical_recorded_down uniqueRoot connected hasAtom noLinks
      reduction presentations contacts positive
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
  have lower : output.AllDegreeAtLeastThree output.initialDownState.remaining := by
    intro atom _
    change 3 ≤ output.degreeIn Finset.univ atom
    have degree := (M.section14RegularizedData_down_boundary uniqueRoot connected hasAtom noLinks).2 atom
    rw [← output.degreeIn_univ_eq_degree path acyclic atom] at degree
    rcases degree with degree | degree <;> omega
  have existsPair : ∃ entry ∈ R.steps, output.PieceIsThirtyThreeA entry.1 entry.2 := by
    obtain ⟨entry, member, pair⟩ := List.countP_pos_iff.mp pairCount
    exact ⟨entry, member, of_decide_eq_true pair⟩
  obtain ⟨pre, current, next, A, post, steps, priorRun, pairStep, suffix, pair, threes⟩ :=
    output.section14_down_first_pair path acyclic regular top bottom noTwo recorded invariant mono lower
      (fun entry member => (properties entry member).1.2.1) existsPair
  refine ⟨fin, current, next, R, pre, post, A, start, finish, steps, priorRun, pairStep,
    suffix, pair, threes, ?_⟩
  exact (properties (current.remaining, A)
    (by rw [steps]; exact List.mem_append_right _ List.mem_cons_self)).2 pair

end
end Boltzmann.Molecule.LabeledMolecule
