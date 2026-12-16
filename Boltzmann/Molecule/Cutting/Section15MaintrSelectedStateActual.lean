module

public import Boltzmann.Molecule.Cutting.Section15MaintrSelectedState
public import Boltzmann.Molecule.Cutting.Section15TransFinalNoTwo

/-!
# Section 15: no assumed current-state map in SELECT2/core initialization

The current complete molecule, its original-atom incidence map and its
well-formedness are the actual preprocessing executor's outputs. The
standard no-two-segments input propagates through all actual cuts. The
chosen working SELECT2 output therefore initializes and exhausts the
central core with no supplied state correspondence or initial invariant.

As in `Section15MaintrSelectedState`, this is the whole-working-macro
SELECT2 implementation, not yet the source componentwise cut-S/DOWN
interleaving or the complete quantitative Proposition 15.10 algorithm.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

private theorem selectedResult_remainder_transport (M : RawIncidence)
    {S T : Finset M.Atom} (equal : S = T) (result : M.ToyCutMainResult S) :
    (equal ▸ result).remainder = result.remainder := by
  cases equal
  rfl

/-- The actual preprocessing remainder inherits the original standard
no-two-segments input through its literal complete-molecule cut history. -/
theorem section15MaintrPreprocess_actual_noTwo (M : RawIncidence) (allC : M.IsCMolecule)
    (orientation : M.BondOrientationWellFormed) (A : Finset M.Atom)
    (data : MoleculeData) (wf : data.WellFormed)
    (initialMap : (M.toyRefinementPiece Finset.univ Finset.univ).ToyCutIncidenceMap data.incidence)
    (noTwo : data.incidence.NoTwoOvSegments) :
    (M.section15MaintrPreprocess_actual_replay allC orientation A data wf initialMap).remainder.incidence.NoTwoOvSegments := by
  unfold section15MaintrPreprocess_actual_replay
  rw [selectedResult_remainder_transport]
  exact (M.section15CutMainActions_noTwo allC Finset.univ data wf initialMap _ noTwo).2

end Boltzmann.Molecule.RawIncidence

namespace Boltzmann.Molecule.MoleculeData
noncomputable section
attribute [local instance] Classical.propDecidable

variable (data : MoleculeData) (wf : data.WellFormed) (allC : data.IsCMolecule)
  (orientation : data.incidence.BondOrientationWellFormed) (A : Finset data.incidence.Atom)

/-- Original selected atoms, using the actual preprocessing state map. -/
def section15MaintrActualSelectedSet : Finset data.incidence.Atom :=
  let result := data.section15MaintrPreprocessExecution wf allC orientation A
  data.incidence.section15MaintrSelectedSet orientation A result.stateMap
    wf.linePathWellFormed allC result.remainderWellFormed

/-- Actual preprocessing and actual working SELECT2 produce the structural
core initial state; none of its properness/degree/forest fields is assumed. -/
theorem section15MaintrActualSelectedState_preprocessed
    (full : data.incidence.IsFull) (noTwo : data.incidence.NoTwoOvSegments)
    (w : data.incidence.Section15TransversalWitness A) :
    data.incidence.Section15MaintrCorePreprocessed A (data.incidence.section15XPlus orientation A)
      ((data.incidence.section15MaintrPreprocess orientation A).2 \
        data.section15MaintrActualSelectedSet wf allC orientation A) := by
  let result := data.section15MaintrPreprocessExecution wf allC orientation A
  exact data.incidence.section15MaintrSelectedState_preprocessed orientation A result.stateMap
    wf.linePathWellFormed allC result.remainderWellFormed wf.parentAcyclic full
    wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts w
    (data.incidence.section15MaintrPreprocess_actual_noTwo allC orientation A data wf
      data.incidence.toyCutInitialStateMap noTwo)

/-- Exact exhaustion of the chosen central run after the actual original
preprocessor and constructed working SELECT2, with no final-state premise. -/
theorem section15MaintrActualSelectedState_core_remaining
    (full : data.incidence.IsFull) (noTwo : data.incidence.NoTwoOvSegments)
    (w : data.incidence.Section15TransversalWitness A)
    (connected : (data.incidence.bondSimpleGraph A).Preconnected)
    (upper : (data.incidence.section15XPlus orientation A).Nonempty) :
    (data.incidence.section15MaintrCoreExecution A (data.incidence.section15XPlus orientation A)
      ((data.incidence.section15MaintrPreprocess orientation A).2 \
        data.section15MaintrActualSelectedSet wf allC orientation A)).2 =
      ((data.incidence.section15MaintrPreprocess orientation A).2 \
        data.section15MaintrActualSelectedSet wf allC orientation A) \
        (A ∪ data.incidence.section15XPlus orientation A) := by
  let result := data.section15MaintrPreprocessExecution wf allC orientation A
  exact data.incidence.section15MaintrSelectedState_core_remaining orientation A result.stateMap
    wf.linePathWellFormed allC result.remainderWellFormed wf.parentAcyclic full noTwo
    wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts w
    (data.incidence.section15MaintrPreprocess_actual_noTwo allC orientation A data wf
      data.incidence.toyCutInitialStateMap noTwo) connected upper

end
end Boltzmann.Molecule.MoleculeData
