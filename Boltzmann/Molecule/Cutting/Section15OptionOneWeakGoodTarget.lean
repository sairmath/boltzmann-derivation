module

public import Boltzmann.Molecule.Cutting.Section15OptionOneWeakCountsMacro
public import Boltzmann.Molecule.Cutting.Section15OptionOneChronologyPieces
public import Boltzmann.Molecule.Cutting.Section15WeakGoodThree
public import Boltzmann.Molecule.Cutting.ToyGoodnessSeparation

/-!
# Option 1: charged ordinary atoms satisfy the source weak-three criterion

Locked source: arXiv:2408.07818v3, Proposition 15.10(1), page 185,
using Definition 9.4(3a), equation (9.46). Every witness belongs to the
original carrier and is uniform on the fixed weak-profile cell. The prior
list is the exact chronological prefix. Empty cells are handled by actual
distinct-end witnesses and vacuous inequalities, not excluded by a new
nonempty-support premise. This is an original-piece criterion, not yet a
native complete-output reader theorem.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence
noncomputable section
open Classical
variable {M : RawIncidence}

/-- The empty cell still has genuine structural witnesses; only its
support-wide inequality is vacuous. -/
theorem section15OptionOneWeakGoodThree_empty
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic) (allC : M.IsCMolecule)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    (d : ℕ) (epsilon : ℝ) (prior : List (Finset M.Atom × Finset M.Atom))
    (S : Finset M.Atom) (a : M.Atom) (degree : M.pieceDegree S {a} a = 3) :
    M.Section15WeakGoodThree d epsilon ∅ prior S a := by
  obtain ⟨b, member, p, q, hp, hq, different, pe, qe⟩ :=
    M.toy_piece_has_distinct_end_edges path allC acyclic top (S := S) (Finset.singleton_nonempty a)
  have equal := Finset.mem_singleton.mp member
  refine ⟨⟨a, rfl, degree⟩, allC _, M.toy_fixed_piece_port_of_degree_three top bottom degree,
    Or.inl ⟨p, q, hp.trans equal, hq.trans equal, different, pe, qe, ?_⟩⟩
  intro z impossible
  exact impossible.elim

end
end Boltzmann.Molecule.RawIncidence

namespace Boltzmann.Molecule.MoleculeData
noncomputable section
open Classical RawIncidence

variable (data : MoleculeData) (wf : data.WellFormed) (allC : data.IsCMolecule)
  (full : data.incidence.IsFull) (noTwo : data.incidence.NoTwoOvSegments)
  (orientation : data.incidence.BondOrientationWellFormed) (A : Finset data.incidence.Atom)

set_option quotPrecheck false in
local notation "M" => data.incidence
set_option quotPrecheck false in
local notation "N" => ((M).section15Select2Macro Finset.univ (M).toyCutInitialStateMap wf A).incidence
set_option quotPrecheck false in
local notation "decoder" => (M).section15Select2MacroAtomEquiv Finset.univ
  (M).toyCutInitialStateMap wf.linePathWellFormed allC wf A (Finset.subset_univ A)

include full noTwo

/-- Every charged nonexceptional original target is an actual singleton
three satisfying the weak part of (9.46), with its exact prior records. -/
theorem section15OptionOneWeakGood_target
    {fin : UpState N} {steps : List (UpState N × Finset (N).Atom)}
    (run : (N).ToyUpRun (N).initialUpState steps fin) (done : fin.remaining = ∅)
    (d : ℕ) (epsilon : ℝ) (profile : (M).Section15WeakTest orientation A → Bool)
    {a : (M).Atom}
    (charged : a ∈ (M).section15WeakChargeTargets orientation
      ((M).section15OptionOneCutRank (section15OptionOneDecodedRecords decoder steps)) profile)
    (ordinary : a ∉ section15OptionOneDecodeSet decoder ((N).section15OptionOneExceptionalAtoms steps)) :
    ∃ i : Fin (section15OptionOneDecodedRecords decoder steps).length,
      ((section15OptionOneDecodedRecords decoder steps).get i).2 = {a} ∧
      (M).Section15WeakGoodThree d epsilon ((M).section15WeakCell orientation d epsilon profile)
        ((section15OptionOneDecodedRecords decoder steps).take i.val)
        ((section15OptionOneDecodedRecords decoder steps).get i).1 a := by
  let records := section15OptionOneDecodedRecords decoder steps
  let rank := (M).section15OptionOneCutRank records
  have aInA := (M).section15WeakChargeTargets_subset orientation rank profile charged
  obtain ⟨i, singleton, _, source, sourceMember, sourceThree, recordEqual⟩ :=
    run.section15_decoded_ordinary_singleton decoder done ⟨a, aInA⟩ ordinary
  have originalThree := ((M).section15OptionOne_macro_pieceIsThree (M).toyCutInitialStateMap
    wf.linePathWellFormed allC wf A source.1.remaining source.2
    (run.section15_entry_cut_subset (N).toyUp_initial_invariant source sourceMember)).mp sourceThree
  have currentShape : (M).PieceIsThree (records.get i).1 {a} := by
    have sameCut : section15OptionOneDecodeSet decoder source.2 = {a} := by
      simpa only [recordEqual] using singleton
    simpa only [records, recordEqual, sameCut] using originalThree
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
        · have target : orientation.childAtom bond.val = a := by
            simpa only [ite_eq_left order] using targetEqual
          exact ⟨⟨orientation.parentAtom bond.val, endpoints.1⟩,
            target ▸ distinct, target ▸ order, Or.inr ⟨target, rfl⟩⟩
        · have target : orientation.parentAtom bond.val = a := by
            simpa only [ite_eq_right order] using targetEqual
          exact ⟨⟨orientation.childAtom bond.val, endpoints.2⟩,
            target ▸ Ne.symm distinct, target ▸ (Nat.le_of_lt (Nat.lt_of_not_ge order)),
            Or.inl ⟨target, rfl⟩⟩
      obtain ⟨b, different, comparison, ends⟩ := chooseOther
      obtain ⟨j, bMember, _⟩ := run.section15_decoded_complete_rank decoder done b
      have before := (M).section15OptionOneCutRank_lt_of_singleton
        (run.section15_decoded_disjoint decoder (N).toyUp_initial_invariant)
        singleton bMember different comparison
      have prior := (M).section15OptionOne_record_mem_prior before
      have macroFull := data.section15OptionOne_free_full wf full
        ((M).toyCutStateSelection Finset.univ (M).toyCutInitialStateMap A)
      have macroNoTop : (N).NoCTopFixedEnd := fun p _ _ => (N).isFull_iff_no_fixedEnd.mp macroFull _
      have positive := (M).section15OptionOne_macro_records_positive (M).toyCutInitialStateMap
        wf.linePathWellFormed allC wf A
        (data.toyCutOutput_noTwoOvSegments wf allC noTwo _ true) macroNoTop run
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
