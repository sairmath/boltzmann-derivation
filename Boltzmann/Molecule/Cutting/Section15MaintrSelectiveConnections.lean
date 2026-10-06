module

public import Boltzmann.Molecule.Cutting.Section15MaintrConnectionCountsActual

/-!
# Original connection lower bound on the SAME core action positions

Source: Proposition 15.10, equations (15.8)--(15.9). The existing literal
actual thirty-three count equals the number of pair/greedy action
occurrences in the chosen core run. This exposes that equality before
selective refinement changes the actual free leaves. The original
connection bound, its denominator ten and constant ten-to-the-fifth
remain unchanged. No physical good count is assumed in this adapter.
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

theorem section15MaintrSelectiveUp_pair_event_lower_bound (source : MoleculeData)
    (wf : source.WellFormed) (allC : source.IsCMolecule)
    (orientation : source.incidence.BondOrientationWellFormed)
    {A : Finset source.incidence.Atom} (w : source.incidence.Section15TransversalWitness A)
    (full : source.incidence.IsFull) (noTwo : source.incidence.NoTwoOvSegments)
    (connected : (source.incidence.bondSimpleGraph A).Preconnected)
    (upper : (source.incidence.section15XPlus orientation A).Nonempty)
    (marks : Finset source.incidence.Atom) (nonempty : A.Nonempty) :
    let state := (source.section15MaintrComponentStage wf allC orientation A noTwo marks).finalState
    let steps := (source.incidence.section15MaintrCoreExecution A
      (source.incidence.section15XPlus orientation A) state.remaining).1
    (((source.incidence.section15UpperConnections orientation A).card : ℚ) -
      10 ^ 5 * (source.incidence.recollisionNumber orientation A + (marks.card : ℚ) +
        (source.incidence.section15XPlusZero orientation A).card)) / 10 ≤
      (steps.filter fun entry => entry.2.isPairOrGreedy).length := by
  dsimp only
  let M := source.incidence
  let state := (source.section15MaintrComponentStage wf allC orientation A noTwo marks).finalState
  have run := (M.section15MaintrCoreExecution_spec A (M.section15XPlus orientation A) state.remaining).1
  have count := run.actual_thirtyThree_count wf.linePathWellFormed wf.parentAcyclic allC noTwo
    wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts orientation w
    (source.section15MaintrCore_initial_seedGone wf allC orientation noTwo marks)
    (source.section15MaintrCore_initial_upper_noTop wf allC orientation w full noTwo marks)
    state.data state.wellFormed state.stateMap
  have actual : section15ActualOutputCount (fun R => R.PieceIsThirtyThree Finset.univ Finset.univ)
      (source.section15MaintrUpCoreActual wf allC orientation w full noTwo connected upper marks).outputs =
      ((M.section15MaintrCoreExecution A (M.section15XPlus orientation A) state.remaining).1.filter
        fun entry => entry.2.isPairOrGreedy).length := by
    unfold section15MaintrUpCoreActual
    rw [cast_outputs]
    exact count
  have bound := source.section15MaintrUpCore_original_connection_lower_bound
    wf allC orientation w full noTwo connected upper marks nonempty
  rw [actual] at bound
  exact bound

end
end Boltzmann.Molecule.MoleculeData
