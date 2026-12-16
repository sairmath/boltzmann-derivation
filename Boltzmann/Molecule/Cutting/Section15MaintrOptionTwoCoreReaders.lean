module

public import Boltzmann.Molecule.Cutting.Section15MaintrUpExecution
public import Boltzmann.Molecule.Cutting.Section15MaintrDnExecution
public import Boltzmann.Molecule.Cutting.Section15MaintrDnComponent

/-!
# Actual saved-core readers for both complete Option 2 executors

Source: Definition 15.9 Option 2(3)--(4), page 184, and its dual.
The exact recorded main actions update the original-coordinate reader;
the two proved surviving-set equalities only transport its index. No
independent carrier, coordinate map, or physics compatibility is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData
open RawIncidence
noncomputable section

variable (data : MoleculeData) (wf : data.WellFormed) (allC : data.IsCMolecule)
  (orientation : data.incidence.BondOrientationWellFormed)
  {A : Finset data.incidence.Atom} (w : data.incidence.Section15TransversalWitness A)
  (full : data.incidence.IsFull) (noTwo : data.incidence.NoTwoOvSegments)
  (connected : (data.incidence.bondSimpleGraph A).Preconnected)
  (extraMarks : Finset data.incidence.Atom) (d : ℕ)

/-- Literal saved-core reader of actual MAINTRUP, on the original source. -/
def section15MaintrUpCoreReader
    (upper : (data.incidence.section15XPlus orientation A).Nonempty) :
    let result := data.section15MaintrUpCoreActual wf allC orientation w full noTwo connected upper extraMarks
    data.incidence.Section15MaintrWeakReader data.layers d
      ((data.section15MaintrComponentStage wf allC orientation A noTwo extraMarks).finalState.remaining \
        (A ∪ data.incidence.section15XPlus orientation A)) result.remainder result.stateMap := by
  let state := (data.section15MaintrComponentStage wf allC orientation A noTwo extraMarks).finalState
  let run := (data.incidence.section15MaintrCoreExecution_spec A
    (data.incidence.section15XPlus orientation A) state.remaining).1
  let reader := data.section15MaintrWeakComponentReader wf allC orientation A noTwo extraMarks d
  exact Section15MaintrWeakReader.transport (M := data.incidence)
    (data.section15MaintrComponentStage_core_remaining
      wf allC orientation A noTwo extraMarks full w connected upper) _
    (Section15MaintrWeakReader.transport run.remaining_fold _
      (reader.mainActions allC state.wellFormed
        ((data.incidence.section15MaintrCoreExecution A
          (data.incidence.section15XPlus orientation A) state.remaining).1.map Prod.snd)))

/-- Literal saved-core reader of actual MAINTRDN; only action control was reversed. -/
def section15MaintrDnCoreReader
    (lower : (data.incidence.section15XMinus orientation A).Nonempty) :
    let result := data.section15MaintrDnCoreActual wf allC orientation w full noTwo connected lower extraMarks
    data.incidence.Section15MaintrWeakReader data.layers d
      ((data.section15MaintrDnComponentStage wf allC orientation A noTwo extraMarks).finalState.remaining \
        (A ∪ data.incidence.section15XMinus orientation A)) result.remainder result.stateMap := by
  let state := (data.section15MaintrDnComponentStage wf allC orientation A noTwo extraMarks).finalState
  let run := (data.incidence.toyReverse.section15MaintrCoreExecution_spec A
    (data.incidence.section15XMinus orientation A) state.remaining).1
  let reader := data.section15MaintrDnComponentReader wf allC orientation A noTwo extraMarks d
  exact Section15MaintrWeakReader.transport (M := data.incidence)
    (data.section15MaintrDnComponentStage_core_remaining
      wf allC orientation A noTwo extraMarks full w connected lower) _
    (Section15MaintrWeakReader.transport (section15MaintrDnOriginalActions_fold run) _
      (reader.mainActions allC state.wellFormed
        (data.incidence.section15MaintrDnOriginalActions
          (data.incidence.toyReverse.section15MaintrCoreExecution A
            (data.incidence.section15XMinus orientation A) state.remaining).1)))

end
end Boltzmann.Molecule.MoleculeData
