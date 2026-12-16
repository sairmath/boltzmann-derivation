module

public import Boltzmann.Molecule.Cutting.Section15TransFinalShapes
public import Boltzmann.Molecule.Cutting.Section15TransFinalNoTwo
public import Boltzmann.Molecule.Cutting.ToyDownFourComponents

/-!
# Actual UP/DOWN terminal sweep output bounds

Locked source: arXiv:2408.07818v3, Proposition 15.6, page 182, reusing
the proved Section 11 sweep theorems. These statements concern the exact
chosen `section15ActualSweep` output list. No replacement sweep, physical
goodness assumption, or target-output certificate is introduced.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

noncomputable section
attribute [local instance] Classical.propDecidable

/-- An actual component mark rules out that same component being full. -/
theorem section15_full_component_count_zero (M : RawIncidence)
    (marked : ∀ r : M.AtomIn Finset.univ, ∃ b : M.AtomIn Finset.univ,
      M.SameBondComponentWithin Finset.univ r b ∧ M.degreeIn Finset.univ b.1 ≤ 3) :
    (Finset.univ.filter (fun c : M.BondComponent Finset.univ =>
      ∀ a ∈ M.toyBondComponentAtoms Finset.univ c, M.degreeIn Finset.univ a = 4)).card = 0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro c hc
  let r : M.AtomIn Finset.univ := Quotient.out c
  obtain ⟨b, same, low⟩ := marked r
  have member : b.1 ∈ M.toyBondComponentAtoms Finset.univ c := by
    apply (M.toy_mem_bondComponentAtoms Finset.univ c b).mpr
    exact ((M.bondComponentMk_eq_iff Finset.univ r b).mpr same).symm.trans (Quotient.out_eq c)
  have four := (Finset.mem_filter.mp hc).2 b.1 member
  omega

end
end Boltzmann.Molecule.RawIncidence

namespace Boltzmann.Molecule.MoleculeData

noncomputable section
attribute [local instance] Classical.propDecidable

private theorem result_cast_outputs {M : RawIncidence} {S T : Finset M.Atom}
    (h : S = T) (result : M.ToyCutMainResult S) : (h ▸ result).outputs = result.outputs := by
  subst T
  rfl

/-- The terminal-set cast changes no actual emitted molecule. -/
theorem section15ActualSweep_outputs (data : MoleculeData) (wf : data.WellFormed)
    (hC : data.IsCMolecule) (direction : RawIncidence.Section15SweepDirection) :
    (data.section15ActualSweep wf hC direction).outputs =
      (data.incidence.toyCutMainActions hC Finset.univ data wf
        data.incidence.toyCutInitialStateMap (data.section15SweepActions wf direction)).outputs :=
  result_cast_outputs (data.section15SweepActions_spec wf direction).2 _

/-- Every output of the actual chosen UP sweep is elementary, is not B or
forty-four, and its number of fours is bounded by actual full components. -/
theorem section15ActualSweep_up_spec (data : MoleculeData) (wf : data.WellFormed)
    (hC : data.IsCMolecule) (noTwo : data.incidence.NoTwoOvSegments)
    (noTop : data.incidence.NoCTopFixedEnd) :
    (∀ output ∈ (data.section15ActualSweep wf hC .up).outputs,
      output.incidence.PieceIsElementary Finset.univ Finset.univ ∧
      ¬ output.incidence.PieceIsThirtyThreeB Finset.univ Finset.univ ∧
      ¬ output.incidence.PieceIsFortyFour Finset.univ Finset.univ) ∧
    ((data.section15ActualSweep wf hC .up).outputs.filter fun output =>
      decide (output.incidence.PieceIsFour Finset.univ Finset.univ)).length ≤
      (Finset.univ.filter (fun c : data.incidence.BondComponent Finset.univ =>
        ∀ a ∈ data.incidence.toyBondComponentAtoms Finset.univ c,
          data.incidence.degreeIn Finset.univ a = 4)).card := by
  let M := data.incidence
  obtain ⟨steps, fin, run, _, paired⟩ := (data.section15SweepActions_spec wf .up).1
  have shapes := run.section15_actual_output_shapes wf.linePathWellFormed hC paired
    M.toyUp_initial_invariant data wf M.toyCutInitialStateMap
  have sourceShapes := run.section15_piece_shapes wf.linePathWellFormed wf.parentAcyclic hC
    wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts noTwo M.toyUp_initial_invariant
    (M.monoProperty_initialUpState noTop)
  have actual := data.toyCutUp_actual_outputs wf hC wf.atomsHaveTwoTopPorts
    wf.atomsHaveTwoBottomPorts noTwo noTop run paired
  rw [data.section15ActualSweep_outputs wf hC .up]
  refine ⟨?_, ?_⟩
  · intro output member
    obtain ⟨entry, he, shape⟩ := RawIncidence.section15_list_related shapes output member
    obtain ⟨hentry, hne⟩ := List.mem_filter.mp he
    have source := sourceShapes entry hentry (Finset.nonempty_iff_ne_empty.mpr (of_decide_eq_true hne))
    have excluded := RawIncidence.section15Trans_shapes_exclude_bad_pairs source
    exact ⟨(actual.1 output member).2,
      fun h => excluded.1 (shape.thirtyThreeB.mp h), fun h => excluded.2 (shape.2.2.2.2.mp h)⟩
  · rw [actual.2.1]
    exact M.toyUp_four_count_le_full_components wf.linePathWellFormed wf.parentAcyclic hC
      wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts noTop run

/-- The actual chosen DOWN sweep uses original incidence shapes, with
the same original full-component budget as in the existing dual theorem. -/
theorem section15ActualSweep_down_spec (data : MoleculeData) (wf : data.WellFormed)
    (hC : data.IsCMolecule) (noTwo : data.incidence.NoTwoOvSegments)
    (noBottom : data.incidence.NoCBottomFixedEndIn Finset.univ Finset.univ) :
    (∀ output ∈ (data.section15ActualSweep wf hC .down).outputs,
      output.incidence.PieceIsElementary Finset.univ Finset.univ ∧
      ¬ output.incidence.PieceIsThirtyThreeB Finset.univ Finset.univ ∧
      ¬ output.incidence.PieceIsFortyFour Finset.univ Finset.univ) ∧
    ((data.section15ActualSweep wf hC .down).outputs.filter fun output =>
      decide (output.incidence.PieceIsFour Finset.univ Finset.univ)).length ≤
      (Finset.univ.filter (fun c : data.incidence.BondComponent Finset.univ =>
        ∀ a ∈ data.incidence.toyBondComponentAtoms Finset.univ c,
          data.incidence.degreeIn Finset.univ a = 4)).card := by
  let M := data.incidence
  obtain ⟨steps, fin, run, _, paired⟩ := (data.section15SweepActions_spec wf .down).1
  have shapes := RawIncidence.ToyDownRun.section15_actual_output_shapes M wf.linePathWellFormed
    hC run paired M.toyReverse.toyUp_initial_invariant data wf M.toyCutInitialStateMap
  have sourceShapes := run.section15_piece_shapes (M.toyReverse_linePath wf.linePathWellFormed)
    (M.toyReverse_parentAcyclic wf.parentAcyclic) hC
    (M.toyReverse_twoTopPorts wf.atomsHaveTwoBottomPorts)
    (M.toyReverse_twoBottomPorts wf.atomsHaveTwoTopPorts) (M.toyReverse_noTwoOvSegments noTwo)
    M.toyReverse.toyUp_initial_invariant
    (M.toyReverse.monoProperty_initialUpState (M.toyReverse_noCTopFixedEnd noBottom))
  have actual := data.toyCutDown_actual_outputs wf hC wf.atomsHaveTwoTopPorts
    wf.atomsHaveTwoBottomPorts noTwo noBottom run paired
  rw [data.section15ActualSweep_outputs wf hC .down]
  refine ⟨?_, ?_⟩
  · intro output member
    obtain ⟨entry, he, shape⟩ := RawIncidence.section15_list_related shapes output member
    obtain ⟨hentry, hne⟩ := List.mem_filter.mp he
    have source := sourceShapes entry hentry (Finset.nonempty_iff_ne_empty.mpr (of_decide_eq_true hne))
    have original : M.PieceIsTwo entry.1.remaining entry.2 ∨ M.PieceIsThree entry.1.remaining entry.2 ∨
        M.PieceIsFour entry.1.remaining entry.2 ∨ M.PieceIsThirtyThreeA entry.1.remaining entry.2 := by
      simpa only [M.toyReverse_pieceIsTwo hC, M.toyReverse_pieceIsThree hC,
        M.toyReverse_pieceIsFour hC, M.toyReverse_pieceIsThirtyThreeA hC] using source
    have excluded := RawIncidence.section15Trans_shapes_exclude_bad_pairs original
    exact ⟨(actual.1 output member).2,
      fun h => excluded.1 (shape.thirtyThreeB.mp h), fun h => excluded.2 (shape.2.2.2.2.mp h)⟩
  · rw [actual.2.1]
    exact M.toyDown_four_count_le_full_components wf.linePathWellFormed wf.parentAcyclic hC
      wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts noBottom run

/-- On genuinely marked components, the chosen UP sweep emits only the
allowed terminal elementary shapes and emits no four. -/
theorem section15ActualSweep_up_marked (data : MoleculeData) (wf : data.WellFormed)
    (hC : data.IsCMolecule) (noTwo : data.incidence.NoTwoOvSegments)
    (noTop : data.incidence.NoCTopFixedEnd)
    (marked : ∀ r : data.incidence.AtomIn Finset.univ,
      ∃ b : data.incidence.AtomIn Finset.univ,
        data.incidence.SameBondComponentWithin Finset.univ r b ∧
        data.incidence.degreeIn Finset.univ b.1 ≤ 3) :
    ∀ output ∈ (data.section15ActualSweep wf hC .up).outputs,
      output.incidence.PieceIsElementary Finset.univ Finset.univ ∧
      ¬ output.incidence.PieceIsFour Finset.univ Finset.univ ∧
      ¬ output.incidence.PieceIsThirtyThreeB Finset.univ Finset.univ ∧
      ¬ output.incidence.PieceIsFortyFour Finset.univ Finset.univ := by
  obtain ⟨shapes, count⟩ := data.section15ActualSweep_up_spec wf hC noTwo noTop
  rw [data.incidence.section15_full_component_count_zero marked] at count
  have empty := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero count)
  intro output member
  obtain ⟨elementary, noB, no44⟩ := shapes output member
  refine ⟨elementary, ?_, noB, no44⟩
  intro four
  have bad : output ∈ (data.section15ActualSweep wf hC .up).outputs.filter
      (fun output => decide (output.incidence.PieceIsFour Finset.univ Finset.univ)) :=
    List.mem_filter.mpr ⟨member, decide_eq_true four⟩
  rw [empty] at bad
  exact List.not_mem_nil bad

/-- The same original-carrier terminal conclusion for DOWN. -/
theorem section15ActualSweep_down_marked (data : MoleculeData) (wf : data.WellFormed)
    (hC : data.IsCMolecule) (noTwo : data.incidence.NoTwoOvSegments)
    (noBottom : data.incidence.NoCBottomFixedEndIn Finset.univ Finset.univ)
    (marked : ∀ r : data.incidence.AtomIn Finset.univ,
      ∃ b : data.incidence.AtomIn Finset.univ,
        data.incidence.SameBondComponentWithin Finset.univ r b ∧
        data.incidence.degreeIn Finset.univ b.1 ≤ 3) :
    ∀ output ∈ (data.section15ActualSweep wf hC .down).outputs,
      output.incidence.PieceIsElementary Finset.univ Finset.univ ∧
      ¬ output.incidence.PieceIsFour Finset.univ Finset.univ ∧
      ¬ output.incidence.PieceIsThirtyThreeB Finset.univ Finset.univ ∧
      ¬ output.incidence.PieceIsFortyFour Finset.univ Finset.univ := by
  obtain ⟨shapes, count⟩ := data.section15ActualSweep_down_spec wf hC noTwo noBottom
  rw [data.incidence.section15_full_component_count_zero marked] at count
  have empty := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero count)
  intro output member
  obtain ⟨elementary, noB, no44⟩ := shapes output member
  refine ⟨elementary, ?_, noB, no44⟩
  intro four
  have bad : output ∈ (data.section15ActualSweep wf hC .down).outputs.filter
      (fun output => decide (output.incidence.PieceIsFour Finset.univ Finset.univ)) :=
    List.mem_filter.mpr ⟨member, decide_eq_true four⟩
  rw [empty] at bad
  exact List.not_mem_nil bad

end
end Boltzmann.Molecule.MoleculeData
