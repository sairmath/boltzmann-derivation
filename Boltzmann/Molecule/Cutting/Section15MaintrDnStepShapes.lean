module

public import Boltzmann.Molecule.Cutting.Section15MaintrDnRefinements
public import Boltzmann.Molecule.Cutting.Section15MaintrCoreShapesPairs

/-!
# Original local refinement shapes in MAINTRDN

Source: arXiv:2408.07818v3, dual Definition 15.9 Option 2(3) and
Proposition 15.10, pages 184--185. Reverse incidence chooses control only.
Each original macro-first action retains all source selected atoms and
internal order. Its cross pair is A on the actual ORIGINAL free output,
not merely on a reversed combinatorial molecule.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence
noncomputable section
attribute [local instance] Classical.propDecidable
variable {M : RawIncidence}

/-- All original chronological local refinements have the source two,
three or thirty-three shape, including the triple's actual second pre-state. -/
theorem section15MaintrDnCoreStep_original_refinement_shapes
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (allC : M.IsCMolecule) (noTwo : M.NoTwoOvSegments)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    (orientation : M.BondOrientationWellFormed) {A S T : Finset M.Atom}
    (w : M.Section15TransversalWitness A) {op : ToyMainAction M.toyReverse}
    (step : M.toyReverse.Section15MaintrUpCoreStep (M.toyReverse_bondOrientation orientation) A S op T)
    (seedGone : Disjoint S (M.toyReverse.section15XPlusZero (M.toyReverse_bondOrientation orientation) A))
    (noTop : M.toyReverse.NoCTopFixedEndIn S
      (S ∩ M.toyReverse.section15XPlus (M.toyReverse_bondOrientation orientation) A)) :
    ∀ entry ∈ (M.section15UnreverseAction op).entries ⟨S, ∅, ∅⟩,
      M.PieceIsTwo entry.1.remaining entry.2 ∨ M.PieceIsThree entry.1.remaining entry.2 ∨
        M.PieceIsThirtyThree entry.1.remaining entry.2 := by
  have source := step.refinement_shapes (M.toyReverse_linePath path) (M.toyReverse_parentAcyclic acyclic)
    allC (M.toyReverse_noTwoOvSegments noTwo) (M.toyReverse_twoTopPorts bottom)
    (M.toyReverse_twoBottomPorts top) (M.toyReverse_bondOrientation orientation) w.toyReverse seedGone noTop
  intro entry member
  change entry ∈ (M.section15UnreverseAction op).entries
    (M.section15MaintrDnOriginalState ⟨S, ∅, ∅⟩) at member
  rw [M.section15MaintrDn_action_entries] at member
  obtain ⟨original, inOriginal, rfl⟩ := List.mem_map.mp member
  simpa only [section15MaintrDnOriginalEntry, section15MaintrDnOriginalState,
    M.toyReverse_pieceIsTwo allC, M.toyReverse_pieceIsThree allC,
    M.toyReverse_pieceIsThirtyThree allC] using source original inOriginal

/-- The unsplit actual lower/base cross pair is A on the original data.
No physical A-goodness claim is inferred from this shape classification. -/
theorem section15MaintrDnCoreStep_upperPair_actual_thirtyThreeA
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (allC : M.IsCMolecule) (noTwo : M.NoTwoOvSegments)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    (orientation : M.BondOrientationWellFormed) {A S T : Finset M.Atom}
    (w : M.Section15TransversalWitness A) {n p : M.Atom}
    (step : M.toyReverse.Section15MaintrUpCoreStep (M.toyReverse_bondOrientation orientation)
      A S (.upperPair n p) T)
    (seedGone : Disjoint S (M.toyReverse.section15XPlusZero (M.toyReverse_bondOrientation orientation) A))
    (noTop : M.toyReverse.NoCTopFixedEndIn S
      (S ∩ M.toyReverse.section15XPlus (M.toyReverse_bondOrientation orientation) A))
    (data : MoleculeData) (wf : data.WellFormed)
    (stateMap : (M.toyRefinementPiece S S).ToyCutIncidenceMap data.incidence) :
    (data.toyCutOutput wf (M.toyCutStateSelection S stateMap {n,p}) true).incidence.PieceIsThirtyThreeA
      Finset.univ Finset.univ := by
  have source := step.upperPair_thirtyThreeA (M.toyReverse_linePath path)
    (M.toyReverse_parentAcyclic acyclic) allC (M.toyReverse_noTwoOvSegments noTwo)
    (M.toyReverse_twoTopPorts bottom) (M.toyReverse_twoBottomPorts top)
    (M.toyReverse_bondOrientation orientation) w.toyReverse seedGone noTop
  have original : M.PieceIsThirtyThreeA S {n,p} :=
    (M.toyReverse_pieceIsThirtyThreeA allC S {n,p}).mp source
  exact (M.section15Trans_actual_free_shapes S stateMap path allC wf {n,p}
    (step.atoms_subset.trans Finset.inter_subset_left)).2.2.2.1.mpr original

end
end Boltzmann.Molecule.RawIncidence
