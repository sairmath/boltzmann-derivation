module

public import Boltzmann.Molecule.Cutting.Section15OptionOneDownReadRun
public import Boltzmann.Molecule.Cutting.Section15TransUpCounts

/-!
# Original weak witnesses and exceptional atoms for Option 1 DOWN

Source: Proposition 15.10(1), dual of the central UP argument on page185.
Only the raw legal-step analysis is reversed. Every decoded current and
prior record is on the original complete molecule and its original cell.
Exceptional counts use the unchanged literal multigraph recollision rank.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData
noncomputable section
open Classical RawIncidence

variable (data : MoleculeData) (wf : data.WellFormed) (allC : data.IsCMolecule)
  (full : data.incidence.IsFull) (noTwo : data.incidence.NoTwoOvSegments)
  (A : Finset data.incidence.Atom)

set_option quotPrecheck false in
local notation "M" => data.incidence
set_option quotPrecheck false in
local notation "N" => ((M).section15Select2Macro Finset.univ (M).toyCutInitialStateMap wf A).incidence
set_option quotPrecheck false in
local notation "macroWF" => (M).section15Select2Macro_wellFormed Finset.univ (M).toyCutInitialStateMap wf A
set_option quotPrecheck false in
local notation "macroC" => (M).section15Select2Macro_isCMolecule Finset.univ (M).toyCutInitialStateMap
  wf.linePathWellFormed allC wf A (Finset.subset_univ A)
set_option quotPrecheck false in
local notation "decoder" => (M).section15Select2MacroAtomEquiv Finset.univ
  (M).toyCutInitialStateMap wf.linePathWellFormed allC wf A (Finset.subset_univ A)

include full noTwo

theorem section15OptionOneDown_macro_records_positive
    {fin : UpState (N).toyReverse} {steps : List (UpState (N).toyReverse × Finset (N).Atom)}
    (run : (N).ToyDownRun (N).toyReverse.initialUpState steps fin) :
    ∀ entry ∈ section15OptionOneDecodedRecords («N» := (N).toyReverse) decoder steps,
      ∀ a ∈ entry.2, 0 < (M).pieceDegree entry.1 entry.2 a := by
  intro entry recorded a member
  obtain ⟨source, sourceMember, rfl⟩ := List.mem_map.mp recorded
  obtain ⟨b, bMember, rfl⟩ := Finset.mem_image.mp member
  have inside := run.section15_entry_cut_subset (N).toyReverse.toyUp_initial_invariant source sourceMember
  have degree := (M).section15OptionOne_macro_pieceDegree (M).toyCutInitialStateMap
    wf.linePathWellFormed allC wf A source.1.remaining source.2 inside b bMember
  dsimp only [section15OptionOneDecodeState, section15OptionOneDecodeSet] at degree ⊢
  rw [← degree]
  have macroFull := data.section15OptionOne_free_full wf full
    ((M).toyCutStateSelection Finset.univ (M).toyCutInitialStateMap A)
  have reverseNoTop : (N).toyReverse.NoCTopFixedEnd := fun p _ _ =>
    (N).toyReverse.isFull_iff_no_fixedEnd.mp macroFull _
  have positive := run.section15_entry_pieceDegree_pos
    ((N).toyReverse_linePath (macroWF).linePathWellFormed)
    ((N).toyReverse_parentAcyclic (macroWF).parentAcyclic) macroC
    ((N).toyReverse_twoTopPorts (macroWF).atomsHaveTwoBottomPorts)
    ((N).toyReverse_twoBottomPorts (macroWF).atomsHaveTwoTopPorts)
    ((N).toyReverse_noTwoOvSegments (data.toyCutOutput_noTwoOvSegments wf allC noTwo _ true))
    (N).toyReverse.toyUp_initial_invariant ((N).toyReverse.monoProperty_initialUpState reverseNoTop)
    source sourceMember b bMember
  simpa only [(N).toyReverse_pieceDegree macroC] using positive

theorem section15OptionOneDown_macro_original_exceptional_card
    (orientation : (M).BondOrientationWellFormed)
    (connected : ((M).bondSimpleGraph A).Preconnected) (nonempty : A.Nonempty)
    {fin : UpState (N).toyReverse} {steps : List (UpState (N).toyReverse × Finset (N).Atom)}
    (run : (N).ToyDownRun (N).toyReverse.initialUpState steps fin) (done : fin.remaining = ∅) :
    ((section15OptionOneDecodeSet decoder
      ((N).toyReverse.section15OptionOneExceptionalAtoms steps)).card : ℤ) ≤
        2 * (M).recollisionNumber orientation A + 1 := by
  have macroNonempty : (Finset.univ : Finset (N).Atom).Nonempty := by
    obtain ⟨a, member⟩ := nonempty
    exact ⟨(decoder).symm ⟨a, member⟩, Finset.mem_univ _⟩
  have macroConnected := (M).section15OptionOne_macro_preconnected Finset.univ
    (M).toyCutInitialStateMap wf.linePathWellFormed allC wf A (Finset.subset_univ A) orientation connected
  have reverseConnected : ((N).toyReverse.bondSimpleGraph Finset.univ).Preconnected := by
    rwa [(N).toyReverse_bondSimpleGraph]
  have bound := run.section15_exceptional_card_le_rank
    ((N).toyReverse_linePath (macroWF).linePathWellFormed)
    ((N).toyReverse_parentAcyclic (macroWF).parentAcyclic) macroC
    ((N).toyReverse_twoTopPorts (macroWF).atomsHaveTwoBottomPorts)
    ((N).toyReverse_twoBottomPorts (macroWF).atomsHaveTwoTopPorts)
    ((N).toyReverse_noTwoOvSegments (data.toyCutOutput_noTwoOvSegments wf allC noTwo _ true))
    (data.section15OptionOne_free_full wf full _) reverseConnected macroNonempty done
  rw [section15OptionOneDecodeSet_card]
  have rank := (N).section15Reverse_recollisionNumber (macroWF).linePathWellFormed.bondOrientation Finset.univ
  rw [rank] at bound
  exact bound.trans_eq (congrArg (fun r : ℤ => 2 * r + 1)
    ((M).section15Select2Macro_recollisionNumber Finset.univ (M).toyCutInitialStateMap
      wf.linePathWellFormed allC wf A (Finset.subset_univ A) orientation))

/-- Uniform original-cell weak witnesses at actual original DOWN cut
positions. A weak time witness lies in the exact earlier prefix. -/
theorem section15OptionOneDownWeakGood_target
    (orientation : (M).BondOrientationWellFormed)
    {fin : UpState (N).toyReverse} {steps : List (UpState (N).toyReverse × Finset (N).Atom)}
    (run : (N).ToyDownRun (N).toyReverse.initialUpState steps fin) (done : fin.remaining = ∅)
    (d : ℕ) (epsilon : ℝ) (profile : (M).Section15WeakTest orientation A → Bool)
    {a : (M).Atom}
    (charged : a ∈ (M).section15WeakChargeTargets orientation
      ((M).section15OptionOneCutRank (section15OptionOneDecodedRecords («N» := (N).toyReverse) decoder steps)) profile)
    (ordinary : a ∉ section15OptionOneDecodeSet decoder ((N).toyReverse.section15OptionOneExceptionalAtoms steps)) :
    ∃ i : Fin (section15OptionOneDecodedRecords («N» := (N).toyReverse) decoder steps).length,
      ((section15OptionOneDecodedRecords («N» := (N).toyReverse) decoder steps).get i).2 = {a} ∧
      (M).Section15WeakGoodThree d epsilon ((M).section15WeakCell orientation d epsilon profile)
        ((section15OptionOneDecodedRecords («N» := (N).toyReverse) decoder steps).take i.val)
        ((section15OptionOneDecodedRecords («N» := (N).toyReverse) decoder steps).get i).1 a := by
  let records := section15OptionOneDecodedRecords («N» := (N).toyReverse) decoder steps
  let rank := (M).section15OptionOneCutRank records
  have aInA := (M).section15WeakChargeTargets_subset orientation rank profile charged
  obtain ⟨i, singleton, _, source, sourceMember, sourceThree, recordEqual⟩ :=
    run.section15_decoded_ordinary_singleton («N» := (N).toyReverse) decoder done ⟨a, aInA⟩ ordinary
  have sourceThree' := ((N).toyReverse_pieceIsThree macroC _ _).mp sourceThree
  have originalThree := ((M).section15OptionOne_macro_pieceIsThree (M).toyCutInitialStateMap
    wf.linePathWellFormed allC wf A source.1.remaining source.2
    (run.section15_entry_cut_subset (N).toyReverse.toyUp_initial_invariant source sourceMember)).mp sourceThree'
  have currentShape : (M).PieceIsThree (records.get i).1 {a} := by
    have sameCut : section15OptionOneDecodeSet decoder source.2 = {a} := by
      simpa only [recordEqual, section15OptionOneDecodeSet] using singleton
    rw [sameCut] at originalThree
    simpa only [records, recordEqual, section15OptionOneDecodeState, section15OptionOneDecodeSet]
      using originalThree
  have degree : (M).pieceDegree (records.get i).1 {a} a = 3 := by
    obtain ⟨b, carrier, degree⟩ := currentShape
    have same : a = b := Finset.singleton_injective carrier
    simpa only [← same] using degree
  refine ⟨i, singleton, ?_⟩
  by_cases nonempty : ((M).section15WeakCell orientation d epsilon profile).Nonempty
  · obtain ⟨test, selected, targetEqual⟩ := Finset.mem_image.mp charged
    have selected' := (Finset.mem_filter.mp selected).2
    cases test with
    | inl pair =>
      change pair.1.val = a at targetEqual
      obtain ⟨z, hz⟩ := nonempty
      have distinct := (((M).section15WeakCell_test_iff orientation hz (.inl pair)).mpr selected').1
      have degree' : (M).pieceDegree (records.get i).1 {pair.1.val} pair.1.val = 3 := by
        simpa only [targetEqual] using degree
      simpa only [targetEqual] using (M).section15WeakCell_goodThree_of_velocity orientation
        wf.linePathWellFormed wf.parentAcyclic allC wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts
        d epsilon profile (records.take i.val) (records.get i).1 pair selected' distinct degree'
    | inr bond =>
      change (if rank (orientation.parentAtom bond.val) ≤ rank (orientation.childAtom bond.val)
        then orientation.childAtom bond.val else orientation.parentAtom bond.val) = a at targetEqual
      have endpoints := ((M).mem_bondsWithin orientation A bond.val).mp bond.property
      have parent : (M).Parent (orientation.parentAtom bond.val) (orientation.childAtom bond.val) :=
        (orientation.parent_iff_exists_bondEdge _ _).mpr ⟨bond.val, rfl, rfl⟩
      have distinct : orientation.parentAtom bond.val ≠ orientation.childAtom bond.val := by
        intro equal
        exact wf.parentAcyclic.precedes_irrefl _ (equal ▸ (M).precedes_of_parent parent)
      have chooseOther : ∃ b : (M).AtomIn A, b.val ≠ a ∧ rank b.val ≤ rank a ∧
          ((orientation.parentAtom bond.val = a ∧ orientation.childAtom bond.val = b.val) ∨
           (orientation.childAtom bond.val = a ∧ orientation.parentAtom bond.val = b.val)) := by
        by_cases order : rank (orientation.parentAtom bond.val) ≤ rank (orientation.childAtom bond.val)
        · have target : orientation.childAtom bond.val = a := by simpa only [ite_eq_left order] using targetEqual
          exact ⟨⟨orientation.parentAtom bond.val, endpoints.1⟩, target ▸ distinct, target ▸ order,
            Or.inr ⟨target, rfl⟩⟩
        · have target : orientation.parentAtom bond.val = a := by simpa only [ite_eq_right order] using targetEqual
          exact ⟨⟨orientation.childAtom bond.val, endpoints.2⟩, target ▸ Ne.symm distinct,
            target ▸ (Nat.le_of_lt (Nat.lt_of_not_ge order)), Or.inl ⟨target, rfl⟩⟩
      obtain ⟨b, different, comparison, ends⟩ := chooseOther
      obtain ⟨j, bMember, _⟩ := run.section15_decoded_complete_rank («N» := (N).toyReverse) decoder done b
      have before := (M).section15OptionOneCutRank_lt_of_singleton
        (run.section15_decoded_disjoint («N» := (N).toyReverse) decoder (N).toyReverse.toyUp_initial_invariant)
        singleton bMember different comparison
      have prior := (M).section15OptionOne_record_mem_prior before
      have positive := data.section15OptionOneDown_macro_records_positive wf allC full noTwo A run
        (records.get j) (List.get_mem records j) b.val bMember
      exact (M).section15WeakCell_goodThree_of_pair orientation wf.linePathWellFormed allC
        wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts d epsilon profile
        (records.take i.val) (records.get i).1 bond selected' ends degree prior bMember positive
  · have empty := Set.not_nonempty_iff_eq_empty.mp nonempty
    rw [empty]
    exact (M).section15OptionOneWeakGoodThree_empty wf.linePathWellFormed wf.parentAcyclic allC
      wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts d epsilon
      (records.take i.val) (records.get i).1 a degree

end
end Boltzmann.Molecule.MoleculeData
