module

public import Boltzmann.Molecule.Cutting.Section15TransFinalCarrier
public import Boltzmann.Molecule.Cutting.Section15TransFinalSweep
public import Boltzmann.Molecule.Cutting.Section15MacroSweeps

/-!
# The actual terminal UP/DOWN outputs of TRANSDN

The component marks are proved from the normalized transversal and genuine
original connectivity, then transported to the exact actual free or fixed
carrier. No terminal shape or full-component conclusion is an input. The
structural `NoTwoOvSegments` input is explicit and is not an external
collision theorem or a proof of admissibility.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence
noncomputable section
attribute [local instance] Classical.propDecidable
variable {M : RawIncidence}

/-- Merely identifying the terminal original carrier changes no emitted
output of the final direct sweep. -/
theorem Section15MacroSweepResult.finish_cast_outputs {S T : Finset M.Atom}
    (h : S = T) (result : M.Section15MacroSweepResult S) (hC : M.IsCMolecule)
    (direction : Section15SweepDirection) :
    ((h ▸ result).finish hC direction).outputs = (result.finish hC direction).outputs := by
  subst T
  rfl

/-- Selecting a requested original region automatically intersects it
with the actual current carrier. -/
theorem section15Trans_selection_inter (S A : Finset M.Atom) {data : MoleculeData}
    (map : (M.toyRefinementPiece S S).ToyCutIncidenceMap data.incidence) :
    M.toyCutStateSelection S map (S ∩ A) = M.toyCutStateSelection S map A := by
  ext a
  simp only [M.mem_toyCutStateSelection, Finset.mem_inter]
  exact and_iff_right (M.toyFreeAtomEquiv S (map.atoms.symm a)).2

/-- The actual upper free macro has no terminal four, B, or forty-four.
Its degrees are measured in the preceding current carrier, as required by
the source argument, before freeing the upper boundary. -/
theorem section15Trans_actual_upper_outputs
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic) (hC : M.IsCMolecule)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    (orientation : M.BondOrientationWellFormed)
    {A S : Finset M.Atom} (w : M.Section15TransversalWitness A)
    (attached : ∀ a : M.AtomIn w.plus, ∃ b : M.AtomIn w.plus, ∃ c ∈ A,
      M.SameBondComponentWithin w.plus a b ∧ M.Parent b.1 c)
    (finished : A ∩ S = ∅) (noTop : M.NoCTopFixedEndIn S (S ∩ w.plus))
    (data : MoleculeData) (wf : data.WellFormed)
    (map : (M.toyRefinementPiece S S).ToyCutIncidenceMap data.incidence)
    (noTwo : data.incidence.NoTwoOvSegments) :
    let selection := M.toyCutStateSelection S map w.plus
    let free := data.toyCutOutput wf selection true
    let freeWF := data.toyCutOutput_wellFormed wf selection true
    let freeC := data.toyCutOutput_isCMolecule wf selection true
      (map.isCMolecule (M.toyRefinementPiece_isCMolecule hC S S))
    ∀ output ∈ (free.section15ActualSweep freeWF freeC .up).outputs,
      output.incidence.PieceIsElementary Finset.univ Finset.univ ∧
      ¬ output.incidence.PieceIsFour Finset.univ Finset.univ ∧
      ¬ output.incidence.PieceIsThirtyThreeB Finset.univ Finset.univ ∧
      ¬ output.incidence.PieceIsFortyFour Finset.univ Finset.univ := by
  dsimp only
  rw [← M.section15Trans_selection_inter S w.plus map]
  let selection := M.toyCutStateSelection S map (S ∩ w.plus)
  let free := data.toyCutOutput wf selection true
  let freeWF := data.toyCutOutput_wellFormed wf selection true
  let freeMap := M.toyCutStateFreeMap S map path hC wf (S ∩ w.plus) Finset.inter_subset_left
  apply free.section15ActualSweep_up_marked freeWF _
    (data.toyCutOutput_noTwoOvSegments wf
      (map.isCMolecule (M.toyRefinementPiece_isCMolecule hC S S)) noTwo selection true)
  · intro p _ side
    have noFixed := M.section15Trans_actual_noFixedSide path hC free freeMap .top
      (fun p member hp => noTop p member (hC _) hp) p side
    simpa only [free.incidence.portForm_univ] using noFixed
  · exact M.section15Trans_actual_component_marks path hC orientation Finset.inter_subset_left
      free freeWF freeMap
      (M.section15Trans_upper_component_mark path acyclic hC top bottom w attached finished)

/-- Removing the upper set cannot create a bottom fixed end on the lower
set, since a lower atom is never a parent of an upper atom. -/
theorem section15Trans_lower_noBottom
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic) (hC : M.IsCMolecule)
    {A S : Finset M.Atom} (w : M.Section15TransversalWitness A)
    (finished : A ∩ S = ∅) (noBottom : M.NoCBottomFixedEndIn S (S ∩ w.minus)) :
    M.NoCBottomFixedEndIn (S \ w.plus) (S \ w.plus) := by
  have cut := M.section15Trans_noBottom_cut_set path acyclic hC Finset.inter_subset_left noBottom
    (C := w.plus) (fun a ha q hq => w.minus_not_parent q
      (Finset.mem_inter.mp (Finset.mem_sdiff.mp hq).1).2 a (Finset.mem_union_right _ ha))
  have sets : (S ∩ w.minus) \ w.plus = S \ w.plus := by
    rw [section15TransDnFinalMacro_remaining w finished]
    exact Finset.sdiff_eq_self_of_disjoint
      (Finset.disjoint_of_subset_left Finset.inter_subset_right w.disjoint.symm)
  simpa only [sets] using cut

/-- DOWN runs on the literal saved fixed remainder, not on a second free
copy of the lower region. Its component marks follow from a deleted base
atom and the connected original molecule. -/
theorem section15Trans_actual_lower_outputs
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic) (hC : M.IsCMolecule)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    (orientation : M.BondOrientationWellFormed)
    (connected : (M.bondSimpleGraph Finset.univ).Preconnected)
    {A S : Finset M.Atom} (w : M.Section15TransversalWitness A)
    (nonempty : A.Nonempty) (finished : A ∩ S = ∅)
    (noBottom : M.NoCBottomFixedEndIn S (S ∩ w.minus))
    (data : MoleculeData) (wf : data.WellFormed)
    (map : (M.toyRefinementPiece (S \ w.plus) (S \ w.plus)).ToyCutIncidenceMap data.incidence)
    (noTwo : data.incidence.NoTwoOvSegments) :
    ∀ output ∈ (data.section15ActualSweep wf
      (map.isCMolecule (M.toyRefinementPiece_isCMolecule hC _ _)) .down).outputs,
      output.incidence.PieceIsElementary Finset.univ Finset.univ ∧
      ¬ output.incidence.PieceIsFour Finset.univ Finset.univ ∧
      ¬ output.incidence.PieceIsThirtyThreeB Finset.univ Finset.univ ∧
      ¬ output.incidence.PieceIsFortyFour Finset.univ Finset.univ := by
  apply data.section15ActualSweep_down_marked wf _ noTwo
  · intro p _ _ side
    apply M.section15Trans_actual_noFixedSide path hC data map .bottom ?_ p side
    intro q member hside
    exact M.section15Trans_lower_noBottom path acyclic hC w finished noBottom q member (hC _) hside
  · exact M.section15Trans_actual_component_marks path hC orientation (Finset.Subset.refl _)
      data wf map (M.section15Trans_lower_component_mark path acyclic hC top bottom
        connected w nonempty finished)

private theorem macro_cast_fields {S T : Finset M.Atom} (h : S = T)
    (ht : M.Section15MacroSweepResult T = M.Section15MacroSweepResult S)
    (result : M.Section15MacroSweepResult S) :
    (ht.mpr result).outputs = result.outputs ∧
      (ht.mpr result).remainder = result.remainder := by
  subst T
  exact ⟨rfl, rfl⟩

/-- The single actual upper macro emits the proved terminal shapes and
retains the no-two condition on its saved outer remainder. -/
theorem section15Trans_upper_macro_outputs
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic) (hC : M.IsCMolecule)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    (orientation : M.BondOrientationWellFormed)
    {A S : Finset M.Atom} (w : M.Section15TransversalWitness A)
    (attached : ∀ a : M.AtomIn w.plus, ∃ b : M.AtomIn w.plus, ∃ c ∈ A,
      M.SameBondComponentWithin w.plus a b ∧ M.Parent b.1 c)
    (finished : A ∩ S = ∅) (noTop : M.NoCTopFixedEndIn S (S ∩ w.plus))
    (data : MoleculeData) (wf : data.WellFormed)
    (map : (M.toyRefinementPiece S S).ToyCutIncidenceMap data.incidence)
    (noTwo : data.incidence.NoTwoOvSegments) :
    let result := M.section15MacroSweeps hC S data wf map [(w.plus, .up)]
    (∀ output ∈ result.outputs,
      output.incidence.PieceIsElementary Finset.univ Finset.univ ∧
      ¬ output.incidence.PieceIsFour Finset.univ Finset.univ ∧
      ¬ output.incidence.PieceIsThirtyThreeB Finset.univ Finset.univ ∧
      ¬ output.incidence.PieceIsFortyFour Finset.univ Finset.univ) ∧
      result.remainder.incidence.NoTwoOvSegments := by
  dsimp only
  by_cases empty : S ∩ w.plus = ∅
  · have unchanged : S \ w.plus = S := by
      apply Finset.sdiff_eq_self_of_disjoint
      exact Finset.disjoint_iff_inter_eq_empty.mpr empty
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
        M.section15Trans_actual_upper_outputs path acyclic hC top bottom orientation
          w attached finished noTop data wf map noTwo
    · simpa only [section15MacroSweeps] using data.toyCutOutput_noTwoOvSegments wf
        (map.isCMolecule (M.toyRefinementPiece_isCMolecule hC S S)) noTwo
        (M.toyCutStateSelection S map w.plus) false

/-- The actual final upper macro followed by direct lower DOWN introduces
no four, no thirty-three B, and no forty-four. Every emitted output is
elementary. All quantities refer to the exact executor output list. -/
theorem section15Trans_terminal_outputs
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic) (hC : M.IsCMolecule)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    (orientation : M.BondOrientationWellFormed)
    (connected : (M.bondSimpleGraph Finset.univ).Preconnected)
    {A S : Finset M.Atom} (w : M.Section15TransversalWitness A)
    (attached : ∀ a : M.AtomIn w.plus, ∃ b : M.AtomIn w.plus, ∃ c ∈ A,
      M.SameBondComponentWithin w.plus a b ∧ M.Parent b.1 c)
    (nonempty : A.Nonempty) (finished : A ∩ S = ∅)
    (noTop : M.NoCTopFixedEndIn S (S ∩ w.plus))
    (noBottom : M.NoCBottomFixedEndIn S (S ∩ w.minus))
    (data : MoleculeData) (wf : data.WellFormed)
    (map : (M.toyRefinementPiece S S).ToyCutIncidenceMap data.incidence)
    (noTwo : data.incidence.NoTwoOvSegments) :
    ∀ output ∈ ((M.section15MacroSweeps hC S data wf map [(w.plus, .up)]).finish hC .down).outputs,
      output.incidence.PieceIsElementary Finset.univ Finset.univ ∧
      ¬ output.incidence.PieceIsFour Finset.univ Finset.univ ∧
      ¬ output.incidence.PieceIsThirtyThreeB Finset.univ Finset.univ ∧
      ¬ output.incidence.PieceIsFortyFour Finset.univ Finset.univ := by
  let upper := M.section15MacroSweeps hC S data wf map [(w.plus, .up)]
  obtain ⟨upperShapes, lowerNoTwo⟩ := M.section15Trans_upper_macro_outputs path acyclic hC
    top bottom orientation w attached finished noTop data wf map noTwo
  have lowerShapes := M.section15Trans_actual_lower_outputs path acyclic hC top bottom orientation
    connected w nonempty finished noBottom upper.remainder upper.remainderWellFormed upper.stateMap lowerNoTwo
  intro output member
  change output ∈ upper.outputs ++ _ at member
  rcases List.mem_append.mp member with member | member
  · exact upperShapes output member
  · exact lowerShapes output member

end
end Boltzmann.Molecule.RawIncidence
