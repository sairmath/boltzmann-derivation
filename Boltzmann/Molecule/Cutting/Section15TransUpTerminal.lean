module

public import Boltzmann.Molecule.Cutting.Section15TransFinalTerminal
public import Boltzmann.Molecule.Cutting.Section15TransUpActual

/-!
# Actual terminal DOWN/UP outputs for TRANSUP

Locked source: arXiv:2408.07818v3, Proposition 15.6, printed page 182.
Only the source combinatorial mark argument is reversed. All free/fixed
cuts, incidence maps, complete molecules, sweeps, and output predicates
in this module use the original unreversed actual carrier.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence
noncomputable section
attribute [local instance] Classical.propDecidable
variable {M : RawIncidence}

/-- Undo source direction reversal on a transversal witness, with literal
original atom sets and the original parent relation. -/
def Section15TransversalWitness.unreverse {A : Finset M.Atom}
    (w : M.toyReverse.Section15TransversalWitness A) : M.Section15TransversalWitness A where
  plus := w.minus
  minus := w.plus
  disjoint := w.disjoint.symm
  cover := by rw [Finset.union_comm]; exact w.cover
  minus_not_parent := by
    intro a ha b hb parent
    have reversed := (M.toyReverse_parent b a).mpr parent
    rcases Finset.mem_union.mp hb with hb | hb
    · exact w.base_not_parent b hb a ha reversed
    · exact w.minus_not_parent b hb a (Finset.mem_union_right A ha) reversed
  base_not_parent := by
    intro a ha b hb parent
    exact w.minus_not_parent b hb a (Finset.mem_union_left w.plus ha)
      ((M.toyReverse_parent b a).mpr parent)

/-- The dual of Proposition 15.4(1), normalized entirely as an original
transversal witness rather than a reversed actual molecule. -/
def section15NormalizeTransversalBelow {A : Finset M.Atom}
    (w : M.Section15TransversalWitness A) : M.Section15TransversalWitness A :=
  (M.toyReverse.section15NormalizeTransversal w.toyReverse).unreverse

/-- Every component of the normalized lower side attaches to the base by
an actual original bond, oriented from the base into the lower side. -/
theorem section15AttachedMinus_has_bond {A : Finset M.Atom}
    (w : M.Section15TransversalWitness A) :
    ∀ a : M.AtomIn (M.section15NormalizeTransversalBelow w).minus,
      ∃ b : M.AtomIn (M.section15NormalizeTransversalBelow w).minus, ∃ c ∈ A,
        M.SameBondComponentWithin (M.section15NormalizeTransversalBelow w).minus a b ∧ M.Parent c b.1 := by
  intro a
  obtain ⟨b, c, hc, same, parent⟩ := M.toyReverse.section15AttachedPlus_has_bond w.toyReverse a
  exact ⟨b, c, hc, (M.toyReverse_sameBondComponentWithin _ _ _).mp same,
    (M.toyReverse_parent b.1 c).mp parent⟩

/-- Every surviving attached lower component has a non-full atom in the
original whole current state, before the lower free cut. -/
theorem section15TransUp_lower_component_mark
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic) (hC : M.IsCMolecule)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    {A S : Finset M.Atom} (w : M.Section15TransversalWitness A)
    (attached : ∀ a : M.AtomIn w.minus, ∃ b : M.AtomIn w.minus, ∃ c ∈ A,
      M.SameBondComponentWithin w.minus a b ∧ M.Parent c b.1)
    (finished : A ∩ S = ∅) (r : M.AtomIn (S ∩ w.minus)) :
    ∃ b : M.AtomIn (S ∩ w.minus), M.SameBondComponentWithin (S ∩ w.minus) r b ∧
      M.degreeIn S b.1 ≤ 3 := by
  have attached' : ∀ a : M.toyReverse.AtomIn w.toyReverse.plus,
      ∃ b : M.toyReverse.AtomIn w.toyReverse.plus, ∃ c ∈ A,
        M.toyReverse.SameBondComponentWithin w.toyReverse.plus a b ∧ M.toyReverse.Parent b.1 c := by
    intro a
    obtain ⟨b, c, hc, same, parent⟩ := attached a
    exact ⟨b, c, hc, (M.toyReverse_sameBondComponentWithin _ _ _).mpr same,
      (M.toyReverse_parent b.1 c).mpr parent⟩
  obtain ⟨b, same, degree⟩ := M.toyReverse.section15Trans_upper_component_mark
    (M.toyReverse_linePath path) (M.toyReverse_parentAcyclic acyclic) hC
    (M.toyReverse_twoTopPorts bottom) (M.toyReverse_twoBottomPorts top)
    w.toyReverse attached' finished r
  exact ⟨b, (M.toyReverse_sameBondComponentWithin _ _ _).mp same,
    by simpa only [M.toyReverse_degreeIn hC] using degree⟩

/-- The actual lower free macro is swept by DOWN on the original data. -/
theorem section15TransUp_actual_lower_outputs
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic) (hC : M.IsCMolecule)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    (orientation : M.BondOrientationWellFormed)
    {A S : Finset M.Atom} (w : M.Section15TransversalWitness A)
    (attached : ∀ a : M.AtomIn w.minus, ∃ b : M.AtomIn w.minus, ∃ c ∈ A,
      M.SameBondComponentWithin w.minus a b ∧ M.Parent c b.1)
    (finished : A ∩ S = ∅) (noBottom : M.NoCBottomFixedEndIn S (S ∩ w.minus))
    (data : MoleculeData) (wf : data.WellFormed)
    (map : (M.toyRefinementPiece S S).ToyCutIncidenceMap data.incidence)
    (noTwo : data.incidence.NoTwoOvSegments) :
    let selection := M.toyCutStateSelection S map w.minus
    let free := data.toyCutOutput wf selection true
    let freeWF := data.toyCutOutput_wellFormed wf selection true
    let freeC := data.toyCutOutput_isCMolecule wf selection true
      (map.isCMolecule (M.toyRefinementPiece_isCMolecule hC S S))
    ∀ output ∈ (free.section15ActualSweep freeWF freeC .down).outputs,
      output.incidence.PieceIsElementary Finset.univ Finset.univ ∧
      ¬ output.incidence.PieceIsFour Finset.univ Finset.univ ∧
      ¬ output.incidence.PieceIsThirtyThreeB Finset.univ Finset.univ ∧
      ¬ output.incidence.PieceIsFortyFour Finset.univ Finset.univ := by
  dsimp only
  rw [← M.section15Trans_selection_inter S w.minus map]
  let selection := M.toyCutStateSelection S map (S ∩ w.minus)
  let free := data.toyCutOutput wf selection true
  let freeWF := data.toyCutOutput_wellFormed wf selection true
  let freeMap := M.toyCutStateFreeMap S map path hC wf (S ∩ w.minus) Finset.inter_subset_left
  apply free.section15ActualSweep_down_marked freeWF _
    (data.toyCutOutput_noTwoOvSegments wf
      (map.isCMolecule (M.toyRefinementPiece_isCMolecule hC S S)) noTwo selection true)
  · intro p _ _ side
    exact M.section15Trans_actual_noFixedSide path hC free freeMap .bottom
      (fun p member hp => noBottom p member (hC _) hp) p side
  · exact M.section15Trans_actual_component_marks path hC orientation Finset.inter_subset_left
      free freeWF freeMap
      (M.section15TransUp_lower_component_mark path acyclic hC top bottom w attached finished)

/-- Removing the lower side cannot create a top fixed end on the upper
side, by the original transversal orientation restriction. -/
theorem section15TransUp_upper_noTop
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic) (hC : M.IsCMolecule)
    {A S : Finset M.Atom} (w : M.Section15TransversalWitness A)
    (finished : A ∩ S = ∅) (noTop : M.NoCTopFixedEndIn S (S ∩ w.plus)) :
    M.NoCTopFixedEndIn (S \ w.minus) (S \ w.minus) := by
  have cut := M.section15Trans_noTop_cut_set path acyclic hC Finset.inter_subset_left noTop
    (C := w.minus) (fun a ha q hq => w.minus_not_parent a ha q
      (Finset.mem_union_right _ (Finset.mem_inter.mp (Finset.mem_sdiff.mp hq).1).2))
  have sets : (S ∩ w.plus) \ w.minus = S \ w.minus := by
    rw [section15TransUpFinalMacro_remaining w finished]
    exact Finset.sdiff_eq_self_of_disjoint
      (Finset.disjoint_of_subset_left Finset.inter_subset_right w.disjoint)
  simpa only [sets] using cut

/-- Every component of the saved upper remainder has a genuinely missing
original neighbor, since the nonempty base has already been deleted. -/
theorem section15TransUp_upper_component_mark
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic) (hC : M.IsCMolecule)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    (connected : (M.bondSimpleGraph Finset.univ).Preconnected)
    {A S : Finset M.Atom} (w : M.Section15TransversalWitness A)
    (nonempty : A.Nonempty) (finished : A ∩ S = ∅) (r : M.AtomIn (S \ w.minus)) :
    ∃ b : M.AtomIn (S \ w.minus), M.SameBondComponentWithin (S \ w.minus) r b ∧
      M.degreeIn (S \ w.minus) b.1 ≤ 3 := by
  apply M.section15Trans_remainder_component_mark path acyclic hC top bottom connected ?_ r
  obtain ⟨a, ha⟩ := nonempty
  refine ⟨a, ?_⟩
  intro member
  have bad := Finset.mem_inter.mpr ⟨ha, (Finset.mem_sdiff.mp member).1⟩
  rw [finished] at bad
  exact Finset.notMem_empty _ bad

/-- UP runs directly on the original saved upper fixed remainder. -/
theorem section15TransUp_actual_upper_outputs
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic) (hC : M.IsCMolecule)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    (orientation : M.BondOrientationWellFormed)
    (connected : (M.bondSimpleGraph Finset.univ).Preconnected)
    {A S : Finset M.Atom} (w : M.Section15TransversalWitness A)
    (nonempty : A.Nonempty) (finished : A ∩ S = ∅)
    (noTop : M.NoCTopFixedEndIn S (S ∩ w.plus))
    (data : MoleculeData) (wf : data.WellFormed)
    (map : (M.toyRefinementPiece (S \ w.minus) (S \ w.minus)).ToyCutIncidenceMap data.incidence)
    (noTwo : data.incidence.NoTwoOvSegments) :
    ∀ output ∈ (data.section15ActualSweep wf
      (map.isCMolecule (M.toyRefinementPiece_isCMolecule hC _ _)) .up).outputs,
      output.incidence.PieceIsElementary Finset.univ Finset.univ ∧
      ¬ output.incidence.PieceIsFour Finset.univ Finset.univ ∧
      ¬ output.incidence.PieceIsThirtyThreeB Finset.univ Finset.univ ∧
      ¬ output.incidence.PieceIsFortyFour Finset.univ Finset.univ := by
  apply data.section15ActualSweep_up_marked wf _ noTwo
  · intro p _ side
    have noFixed := M.section15Trans_actual_noFixedSide path hC data map .top
      (fun q member hside => M.section15TransUp_upper_noTop path acyclic hC w finished noTop
        q member (hC _) hside) p side
    simpa only [data.incidence.portForm_univ] using noFixed
  · exact M.section15Trans_actual_component_marks path hC orientation (Finset.Subset.refl _)
      data wf map (M.section15TransUp_upper_component_mark path acyclic hC top bottom
        connected w nonempty finished)

private theorem macro_cast_fields {S T : Finset M.Atom} (h : S = T)
    (ht : M.Section15MacroSweepResult T = M.Section15MacroSweepResult S)
    (result : M.Section15MacroSweepResult S) :
    (ht.mpr result).outputs = result.outputs ∧
      (ht.mpr result).remainder = result.remainder := by
  subst T
  exact ⟨rfl, rfl⟩

/-- The single actual lower macro and its saved outer state. -/
theorem section15TransUp_lower_macro_outputs
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic) (hC : M.IsCMolecule)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    (orientation : M.BondOrientationWellFormed)
    {A S : Finset M.Atom} (w : M.Section15TransversalWitness A)
    (attached : ∀ a : M.AtomIn w.minus, ∃ b : M.AtomIn w.minus, ∃ c ∈ A,
      M.SameBondComponentWithin w.minus a b ∧ M.Parent c b.1)
    (finished : A ∩ S = ∅) (noBottom : M.NoCBottomFixedEndIn S (S ∩ w.minus))
    (data : MoleculeData) (wf : data.WellFormed)
    (map : (M.toyRefinementPiece S S).ToyCutIncidenceMap data.incidence)
    (noTwo : data.incidence.NoTwoOvSegments) :
    let result := M.section15MacroSweeps hC S data wf map [(w.minus, .down)]
    (∀ output ∈ result.outputs,
      output.incidence.PieceIsElementary Finset.univ Finset.univ ∧
      ¬ output.incidence.PieceIsFour Finset.univ Finset.univ ∧
      ¬ output.incidence.PieceIsThirtyThreeB Finset.univ Finset.univ ∧
      ¬ output.incidence.PieceIsFortyFour Finset.univ Finset.univ) ∧
      result.remainder.incidence.NoTwoOvSegments := by
  dsimp only
  by_cases empty : S ∩ w.minus = ∅
  · have unchanged : S \ w.minus = S :=
      Finset.sdiff_eq_self_of_disjoint (Finset.disjoint_iff_inter_eq_empty.mpr empty)
    have fields := macro_cast_fields (M := M) unchanged.symm
      (congrArg M.Section15MacroSweepResult unchanged)
      (M.section15MacroSweeps hC S data wf map [])
    rw [section15MacroSweeps, dite_eq_left empty]
    dsimp only
    erw [fields.1, fields.2]
    exact ⟨by simp [section15MacroSweeps], by simpa only [section15MacroSweeps] using noTwo⟩
  · rw [section15MacroSweeps, dite_eq_right empty]
    refine ⟨?_, ?_⟩
    · simpa only [section15MacroSweeps, List.append_nil] using
        M.section15TransUp_actual_lower_outputs path acyclic hC top bottom orientation
          w attached finished noBottom data wf map noTwo
    · simpa only [section15MacroSweeps] using data.toyCutOutput_noTwoOvSegments wf
        (map.isCMolecule (M.toyRefinementPiece_isCMolecule hC S S)) noTwo
        (M.toyCutStateSelection S map w.minus) false

/-- The exact original-carrier final TRANSUP sweeps introduce no four,
thirty-three B, or forty-four. -/
theorem section15TransUp_terminal_outputs
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic) (hC : M.IsCMolecule)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    (orientation : M.BondOrientationWellFormed)
    (connected : (M.bondSimpleGraph Finset.univ).Preconnected)
    {A S : Finset M.Atom} (w : M.Section15TransversalWitness A)
    (attached : ∀ a : M.AtomIn w.minus, ∃ b : M.AtomIn w.minus, ∃ c ∈ A,
      M.SameBondComponentWithin w.minus a b ∧ M.Parent c b.1)
    (nonempty : A.Nonempty) (finished : A ∩ S = ∅)
    (noBottom : M.NoCBottomFixedEndIn S (S ∩ w.minus))
    (noTop : M.NoCTopFixedEndIn S (S ∩ w.plus))
    (data : MoleculeData) (wf : data.WellFormed)
    (map : (M.toyRefinementPiece S S).ToyCutIncidenceMap data.incidence)
    (noTwo : data.incidence.NoTwoOvSegments) :
    ∀ output ∈ ((M.section15MacroSweeps hC S data wf map [(w.minus, .down)]).finish hC .up).outputs,
      output.incidence.PieceIsElementary Finset.univ Finset.univ ∧
      ¬ output.incidence.PieceIsFour Finset.univ Finset.univ ∧
      ¬ output.incidence.PieceIsThirtyThreeB Finset.univ Finset.univ ∧
      ¬ output.incidence.PieceIsFortyFour Finset.univ Finset.univ := by
  let lower := M.section15MacroSweeps hC S data wf map [(w.minus, .down)]
  obtain ⟨lowerShapes, upperNoTwo⟩ := M.section15TransUp_lower_macro_outputs path acyclic hC
    top bottom orientation w attached finished noBottom data wf map noTwo
  have upperShapes := M.section15TransUp_actual_upper_outputs path acyclic hC top bottom orientation
    connected w nonempty finished noTop lower.remainder lower.remainderWellFormed lower.stateMap upperNoTwo
  intro output member
  change output ∈ lower.outputs ++ _ at member
  rcases List.mem_append.mp member with member | member
  · exact lowerShapes output member
  · exact upperShapes output member

end
end Boltzmann.Molecule.RawIncidence
