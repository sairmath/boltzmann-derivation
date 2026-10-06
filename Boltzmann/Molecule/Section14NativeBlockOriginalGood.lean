module

public import Boltzmann.Molecule.Section14ReplayedFirstPairGood
public import Boltzmann.Molecule.Section14UniqueThreeFirstPair

/-!
# A complete one-three native block produces original replay goodness

The same recorded tally supplies its first pair and Three prefix. Its
unique initial degree-three atom is already removed, so every atom of
the pair had degree four at the block's start. The original replay
therefore has both fixed-end creators and both good subcases.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence
open Classical MoleculeData.GeneralCutComponents GeneralCutOutputRegular
noncomputable section

/-- A complete recorded one-three native block with a positive pair count
supplies a good original chronological block on original contact support. -/
theorem section14_native_block_original_witnesses
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    (noTwo : data.incidence.NoTwoOvSegments)
    (S A : Finset data.incidence.Atom) (inside : A ⊆ S)
    {d : ℕ} (epsilon : ℝ) (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (support : Set (Definition94Variables d data.incidence))
    (contacts : ∀ state ∈ support, ∀ atom,
      state ∈ (presentations atom).definition73RegularContactStateSet epsilon) :
    let fixed := generalCutOutputData data wf Sᶜ false
    let wfFixed := generalCutOutputData_wellFormed data wf Sᶜ false
    let atoms := generalCutOutputAtomEquiv data wf Sᶜ false
    let decode := fun a : fixed.incidence.Atom => (atoms a).val
    let B := Finset.univ.filter (fun a => decode a ∈ A)
    let free := generalCutOutputData fixed wfFixed B true
    ∀ (joining : free.incidence.Atom),
    free.incidence.degreeIn Finset.univ joining = 3 →
    (∀ a : free.incidence.Atom, a ≠ joining → free.incidence.degreeIn Finset.univ a = 4) →
    free.incidence.NoCBottomFixedEnd →
    ∀ (T : free.incidence.proposition1217Tally) (fin : DownState free.incidence),
    T.start = Finset.univ →
    free.incidence.proposition133DownRecordedRun free.incidence.initialDownState T.steps fin →
    (∀ entry ∈ T.steps, ¬ free.incidence.PieceIsThirtyThreeB entry.1 entry.2 ∧
      ¬ free.incidence.PieceIsFour entry.1 entry.2 ∧ ¬ free.incidence.PieceIsFortyFour entry.1 entry.2) →
    0 < (T.steps.countP fun entry => decide (free.incidence.PieceIsThirtyThreeA entry.1 entry.2)) →
    ∃ R : data.incidence.proposition1217Run,
      ∃ first second : Section14FreeReference data.incidence R.steps,
      ∃ _pair : Section14FirstPairWitness data.incidence R.steps first.port second.port,
      R.start = S ∧ R.remaining = S \ A ∧ R.fourCount = 0 ∧
      (∀ entry ∈ R.steps, data.incidence.PieceIsTwo entry.1 entry.2 ∨
        data.incidence.PieceIsThree entry.1 entry.2 ∨ data.incidence.PieceIsThirtyThreeA entry.1 entry.2) ∧
      ¬ data.incidence.SameMaximalOvSegment (data.incidence.portEdge first.port)
        (data.incidence.portEdge second.port) ∧
      ∀ (links : InitialLinkData data.incidence) (layers : LayerData data.incidence) (index : Fin 2),
        let ctx : GoodnessContext d data.incidence := ⟨epsilon,
          support ∩ nearFarCases d data.incidence epsilon
            (data.incidence.portEdge first.port) (data.incidence.portEdge second.port) index, links, layers⟩
        1 ≤ ctx.goodCount (data.incidence.section14RecordedPieces R.steps) := by
  intro fixed wfFixed atoms decode B free joining three others noBottom T fin start recorded excluded positive
  let wfFree := generalCutOutputData_wellFormed fixed wfFixed B true
  have regFixed := generalCutOutputData_isRegular data wf Sᶜ regular false
  have regFree := generalCutOutputData_isRegular fixed wfFixed B regFixed true
  have noTwoFixed := p1218_actual_output_noTwoOvSegments data wf noTwo Sᶜ false
  have noTwoFree := p1218_actual_output_noTwoOvSegments fixed wfFixed noTwoFixed B true
  let F := free.incidence
  have invariant : F.DownInvariant F.initialDownState :=
    ⟨fun x hx => absurd hx (Finset.notMem_empty x), Or.inl ⟨rfl, rfl⟩,
      fun n hn => absurd hn.symm (Finset.singleton_ne_empty n)⟩
  have mono := F.monoDownProperty_initialDownState noBottom
  have lower : F.AllDegreeAtLeastThree F.initialDownState.remaining := by
    intro a _
    change 3 ≤ F.degreeIn Finset.univ a
    by_cases equal : a = joining
    · rw [equal, three]
    · rw [others a equal]; omega
  have existsPair : ∃ entry ∈ T.steps, F.PieceIsThirtyThreeA entry.1 entry.2 := by
    obtain ⟨entry, member, pair⟩ := List.countP_pos_iff.mp positive
    exact ⟨entry, member, of_decide_eq_true pair⟩
  obtain ⟨pre, current, next, C, post, record, prefixRun, _, _, pair, threes⟩ :=
    F.section14_down_first_pair wfFree.linePathWellFormed wfFree.parentAcyclic regFree
      wfFree.atomsHaveTwoTopPorts wfFree.atomsHaveTwoBottomPorts noTwoFree recorded invariant mono lower
      (fun entry member => (excluded entry member).2.1) existsPair
  have removed := (F.section14_one_three_first_pair_boundary wfFree.linePathWellFormed regFree
    wfFree.atomsHaveTwoTopPorts wfFree.atomsHaveTwoBottomPorts joining others T.toproposition1217Run
      start record prefixRun threes pair).1
  have initialFour : ∀ a ∈ C, F.degreeIn Finset.univ a = 4 := by
    intro a member
    apply others a
    intro equal
    apply removed
    rw [← equal]
    apply T.piece_subset (current.remaining, C) _ member
    rw [record]; exact List.mem_append_right _ List.mem_cons_self
  exact section14_replayed_first_pair_witnesses data wf regular noTwo S A inside epsilon presentations support contacts
    T start excluded pre post current.remaining C record threes pair initialFour

/-- The existing reference API projects the SAME original pair witness. -/
theorem section14_native_block_original_good_references
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    (noTwo : data.incidence.NoTwoOvSegments)
    (S A : Finset data.incidence.Atom) (inside : A ⊆ S)
    {d : ℕ} (epsilon : ℝ) (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (support : Set (Definition94Variables d data.incidence))
    (contacts : ∀ state ∈ support, ∀ atom,
      state ∈ (presentations atom).definition73RegularContactStateSet epsilon) :
    let fixed := generalCutOutputData data wf Sᶜ false
    let wfFixed := generalCutOutputData_wellFormed data wf Sᶜ false
    let atoms := generalCutOutputAtomEquiv data wf Sᶜ false
    let decode := fun a : fixed.incidence.Atom => (atoms a).val
    let B := Finset.univ.filter (fun a => decode a ∈ A)
    let free := generalCutOutputData fixed wfFixed B true
    ∀ (joining : free.incidence.Atom),
    free.incidence.degreeIn Finset.univ joining = 3 →
    (∀ a : free.incidence.Atom, a ≠ joining → free.incidence.degreeIn Finset.univ a = 4) →
    free.incidence.NoCBottomFixedEnd →
    ∀ (T : free.incidence.proposition1217Tally) (fin : DownState free.incidence),
    T.start = Finset.univ →
    free.incidence.proposition133DownRecordedRun free.incidence.initialDownState T.steps fin →
    (∀ entry ∈ T.steps, ¬ free.incidence.PieceIsThirtyThreeB entry.1 entry.2 ∧
      ¬ free.incidence.PieceIsFour entry.1 entry.2 ∧ ¬ free.incidence.PieceIsFortyFour entry.1 entry.2) →
    0 < (T.steps.countP fun entry => decide (free.incidence.PieceIsThirtyThreeA entry.1 entry.2)) →
    ∃ R : data.incidence.proposition1217Run,
      ∃ first second : Section14FreeReference data.incidence R.steps,
      R.start = S ∧ R.remaining = S \ A ∧ R.fourCount = 0 ∧
      (∀ entry ∈ R.steps, data.incidence.PieceIsTwo entry.1 entry.2 ∨
        data.incidence.PieceIsThree entry.1 entry.2 ∨ data.incidence.PieceIsThirtyThreeA entry.1 entry.2) ∧
      ¬ data.incidence.SameMaximalOvSegment (data.incidence.portEdge first.port)
        (data.incidence.portEdge second.port) ∧
      ∀ (links : InitialLinkData data.incidence) (layers : LayerData data.incidence) (index : Fin 2),
        let ctx : GoodnessContext d data.incidence := ⟨epsilon,
          support ∩ nearFarCases d data.incidence epsilon
            (data.incidence.portEdge first.port) (data.incidence.portEdge second.port) index, links, layers⟩
        1 ≤ ctx.goodCount (data.incidence.section14RecordedPieces R.steps) := by
  intro fixed wfFixed atoms decode B free joining three others noBottom T fin start recorded excluded positive
  obtain ⟨R, first, second, _pair, rStart, rEnd, rFour, shapes, notSame, good⟩ :=
    section14_native_block_original_witnesses data wf regular noTwo S A inside
      epsilon presentations support contacts joining three others noBottom T fin start recorded excluded positive
  exact ⟨R, first, second, rStart, rEnd, rFour, shapes, notSame, good⟩

/-- The original edge-only API projects the SAME retained recorded
references, with its public statement unchanged. -/
theorem section14_native_block_original_good
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    (noTwo : data.incidence.NoTwoOvSegments)
    (S A : Finset data.incidence.Atom) (inside : A ⊆ S)
    {d : ℕ} (epsilon : ℝ) (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (support : Set (Definition94Variables d data.incidence))
    (contacts : ∀ state ∈ support, ∀ atom,
      state ∈ (presentations atom).definition73RegularContactStateSet epsilon) :
    let fixed := generalCutOutputData data wf Sᶜ false
    let wfFixed := generalCutOutputData_wellFormed data wf Sᶜ false
    let atoms := generalCutOutputAtomEquiv data wf Sᶜ false
    let decode := fun a : fixed.incidence.Atom => (atoms a).val
    let B := Finset.univ.filter (fun a => decode a ∈ A)
    let free := generalCutOutputData fixed wfFixed B true
    ∀ (joining : free.incidence.Atom),
    free.incidence.degreeIn Finset.univ joining = 3 →
    (∀ a : free.incidence.Atom, a ≠ joining → free.incidence.degreeIn Finset.univ a = 4) →
    free.incidence.NoCBottomFixedEnd →
    ∀ (T : free.incidence.proposition1217Tally) (fin : DownState free.incidence),
    T.start = Finset.univ →
    free.incidence.proposition133DownRecordedRun free.incidence.initialDownState T.steps fin →
    (∀ entry ∈ T.steps, ¬ free.incidence.PieceIsThirtyThreeB entry.1 entry.2 ∧
      ¬ free.incidence.PieceIsFour entry.1 entry.2 ∧ ¬ free.incidence.PieceIsFortyFour entry.1 entry.2) →
    0 < (T.steps.countP fun entry => decide (free.incidence.PieceIsThirtyThreeA entry.1 entry.2)) →
    ∃ (R : data.incidence.proposition1217Run) (first second : data.incidence.Edge),
      R.start = S ∧ R.remaining = S \ A ∧ R.fourCount = 0 ∧
      (∀ entry ∈ R.steps, data.incidence.PieceIsTwo entry.1 entry.2 ∨
        data.incidence.PieceIsThree entry.1 entry.2 ∨ data.incidence.PieceIsThirtyThreeA entry.1 entry.2) ∧
      ∀ (links : InitialLinkData data.incidence) (layers : LayerData data.incidence) (index : Fin 2),
        let ctx : GoodnessContext d data.incidence := ⟨epsilon,
          support ∩ nearFarCases d data.incidence epsilon first second index, links, layers⟩
        1 ≤ ctx.goodCount (data.incidence.section14RecordedPieces R.steps) := by
  intro fixed wfFixed atoms decode B free joining three others noBottom T fin start recorded excluded positive
  obtain ⟨R, first, second, rStart, rEnd, rFour, shapes, _, good⟩ :=
    section14_native_block_original_good_references data wf regular noTwo S A inside
      epsilon presentations support contacts joining three others noBottom T fin start recorded excluded positive
  exact ⟨R, data.incidence.portEdge first.port, data.incidence.portEdge second.port,
    rStart, rEnd, rFour, shapes, good⟩

end
end Boltzmann.Molecule.RawIncidence
