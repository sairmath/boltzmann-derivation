module

public import Boltzmann.Molecule.Section14RootFirstRecordedDown

/-!
# The first pair has the actual root piece in its earlier three-piece prefix

Keep the selected root-first execution. Its first pair occurs strictly after
the root singleton, so every still-initial fixed port at the pair is at an
atom different from the root. This is the premise already proved to supply
a free reference in the earlier root piece.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.LabeledMolecule
open Classical RetainedFixedTopDisintegration
open scoped NNReal
noncomputable section

/-- Locate the first pair in the selected complete root-first execution.
The entire earlier prefix consists of three-pieces, its first piece is the
root singleton, and the original root no longer survives at the pair. -/
theorem section14RegularizedData_physical_root_first_pair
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
    M.section14RegularizedData_physical_root_first_recorded_down uniqueRoot connected hasAtom noLinks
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

end
end Boltzmann.Molecule.LabeledMolecule
