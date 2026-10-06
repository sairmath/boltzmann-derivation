module

public import Boltzmann.Molecule.Cutting.Section15MaintrDnConnectionCountsActual

/-!
# Original lower-connection bound on the same DN action positions

Source: dual Proposition 15.10, equations (15.8)--(15.9). The unchanged
actual DN thirty-three count is exactly the pair/greedy event count of
the chosen reverse-control run. This count is exposed before selective
free refinement, preserving original lower bonds, denominator ten and
the printed ten-to-the-fifth coefficient. No physical good count or
reversed actual output is supplied as a premise.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData
noncomputable section
open Classical RawIncidence

private theorem cast_outputs {M : RawIncidence} {S T : Finset M.Atom}
    (equal : S = T) (result : M.ToyCutMainResult S) :
    (equal ▸ result).outputs = result.outputs := by subst T; rfl

theorem section15MaintrSelectiveDn_pair_event_lower_bound (source : MoleculeData)
    (wf : source.WellFormed) (allC : source.IsCMolecule)
    (orientation : source.incidence.BondOrientationWellFormed)
    {A : Finset source.incidence.Atom} (w : source.incidence.Section15TransversalWitness A)
    (full : source.incidence.IsFull) (noTwo : source.incidence.NoTwoOvSegments)
    (connected : (source.incidence.bondSimpleGraph A).Preconnected)
    (lower : (source.incidence.section15XMinus orientation A).Nonempty)
    (marks : Finset source.incidence.Atom) (nonempty : A.Nonempty) :
    let state := (source.section15MaintrDnComponentStage wf allC orientation A noTwo marks).finalState
    let steps := (source.incidence.toyReverse.section15MaintrCoreExecution A
      (source.incidence.section15XMinus orientation A) state.remaining).1
    (((source.incidence.section15LowerConnections orientation A).card : ℚ) -
      10 ^ 5 * (source.incidence.recollisionNumber orientation A + (marks.card : ℚ) +
        (source.incidence.section15XMinusZero orientation A).card)) / 10 ≤
      (steps.filter fun entry => entry.2.isPairOrGreedy).length := by
  dsimp only
  let M := source.incidence
  let state := (source.section15MaintrDnComponentStage wf allC orientation A noTwo marks).finalState
  let steps := (M.toyReverse.section15MaintrCoreExecution A (M.section15XMinus orientation A) state.remaining).1
  let finalState := (M.toyReverse.section15MaintrCoreExecution A (M.section15XMinus orientation A) state.remaining).2
  have run : M.toyReverse.Section15MaintrUpCoreRun (M.toyReverse_bondOrientation orientation)
      A state.remaining steps finalState := by
    change M.toyReverse.Section15MaintrCoreRun A
      (M.toyReverse.section15XPlus (M.toyReverse_bondOrientation orientation) A) _ _ _
    rw [M.section15MaintrDn_reverse_XPlus orientation A]
    exact (M.toyReverse.section15MaintrCoreExecution_spec A (M.section15XMinus orientation A) state.remaining).1
  have seed : Disjoint state.remaining
      (M.toyReverse.section15XPlusZero (M.toyReverse_bondOrientation orientation) A) := by
    rw [M.section15Reverse_XPlusZero orientation A]
    exact source.section15MaintrDnCore_initial_seedGone wf allC orientation noTwo marks
  have noTop : M.toyReverse.NoCTopFixedEndIn state.remaining
      (state.remaining ∩ M.toyReverse.section15XPlus (M.toyReverse_bondOrientation orientation) A) := by
    rw [M.section15MaintrDn_reverse_XPlus orientation A]
    exact (M.toyReverse_noCTopFixedEndIn allC _ _).mpr
      (source.section15MaintrDnCore_initial_lower_noBottom wf allC orientation noTwo marks w full)
  have count := section15MaintrDnCoreRun_actual_thirtyThree_count wf.linePathWellFormed
    wf.parentAcyclic allC noTwo wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts
    orientation w run seed noTop state.data state.wellFormed state.stateMap
  unfold section15MaintrDnCoreActualReplay at count
  rw [cast_outputs] at count
  have actual : section15ActualOutputCount (fun R => R.PieceIsThirtyThree Finset.univ Finset.univ)
      (source.section15MaintrDnCoreActual wf allC orientation w full noTwo connected lower marks).outputs =
      (steps.filter fun entry => entry.2.isPairOrGreedy).length := by
    unfold section15MaintrDnCoreActual
    rw [cast_outputs]
    unfold section15MaintrDnCoreActualReplay
    rw [cast_outputs]
    exact count
  have bound := source.section15MaintrDnCore_original_connection_lower_bound
    wf allC orientation w full noTwo connected lower marks nonempty
  rw [actual] at bound
  exact bound

end
end Boltzmann.Molecule.MoleculeData
