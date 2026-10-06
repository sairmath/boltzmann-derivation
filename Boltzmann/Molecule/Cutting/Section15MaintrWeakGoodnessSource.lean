module

public import Boltzmann.Molecule.Cutting.Section15MaintrWeakGoodnessRun
public import Boltzmann.Molecule.Cutting.Section15MaintrWeakGoodnessPrefixReader
public import Boltzmann.Molecule.Cutting.Section15MaintrUpCountsActual

/-!
# Source-derived actual MAINTRUP B-output goodness

Source: arXiv:2408.07818v3, Proposition 15.10(2), pages 184--185.
The original finite weak profile determines physical Y1. The actual
preprocessing/componentwise prefix supplies the core's initial reader and
all original coordinate/layer identities. No reader compatibility or
output goodness is assumed. The existing same core run then supplies a
literal composed reader for every actual complete B output, on the image
of the same original weak cell. Atomless data and ordered inner outputs
are not erased. Native component counts and the full P15.10 quantitative
statement are not inferred from these whole-output goodness predicates.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData
open RawIncidence
noncomputable section
attribute [local instance] Classical.propDecidable

variable (data : MoleculeData) (wf : data.WellFormed) (allC : data.IsCMolecule)
  (orientation : data.incidence.BondOrientationWellFormed)
  (A : Finset data.incidence.Atom) (noTwo : data.incidence.NoTwoOvSegments)
  (d : ℕ) (profile : data.incidence.Section15WeakTest orientation A → Bool)

/-- Decorate the existing source core with literal actual cut readers,
starting from the constructed reader of its own saved componentwise prefix. -/
def section15MaintrWeakCoreReadOutputs : List (ToyCutReadOutput data.incidence d) :=
  let marks := data.incidence.section15WeakMarks orientation profile
  let state := (data.section15MaintrComponentStage wf allC orientation A noTwo marks).finalState
  let reader := data.section15MaintrWeakComponentReader wf allC orientation A noTwo marks d
  let steps := (data.incidence.section15MaintrCoreExecution A
    (data.incidence.section15XPlus orientation A) state.remaining).1
  (data.incidence.toyCutMainActionsReaders allC state.remaining state.data state.wellFormed
    state.stateMap (steps.map Prod.snd) data.incidence d reader.read).1

/-- The actual native-carrier B predicate is good on its exact original
cell image. All initial port, layer, seed and mark properties are derived
from the source and its constructed prefix, rather than supplied. -/
theorem section15MaintrWeakCoreReadOutputs_good
    (w : data.incidence.Section15TransversalWitness A) (full : data.incidence.IsFull)
    (epsilon : ℝ) :
    ∀ output ∈ data.section15MaintrWeakCoreReadOutputs wf allC orientation A noTwo d profile,
      output.1.incidence.PieceIsThirtyThreeB Finset.univ Finset.univ →
        output.1.incidence.ToyGoodThirtyThreeB d epsilon
          (output.2 '' data.incidence.section15WeakCell orientation d epsilon profile)
          Finset.univ Finset.univ := by
  let marks := data.incidence.section15WeakMarks orientation profile
  let state := (data.section15MaintrComponentStage wf allC orientation A noTwo marks).finalState
  let reader := data.section15MaintrWeakComponentReader wf allC orientation A noTwo marks d
  let run := (data.incidence.section15MaintrCoreExecution_spec A
    (data.incidence.section15XPlus orientation A) state.remaining).1
  exact run.actual_weak_goodThirtyThreeB wf.linePathWellFormed wf.parentAcyclic allC noTwo
    wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts orientation w
    (data.section15MaintrCore_initial_seedGone wf allC orientation noTwo marks)
    (data.section15MaintrCore_initial_upper_noTop wf allC orientation w full noTwo marks)
    state.data state.wellFormed state.stateMap data.layers d reader.read reader.port reader.layer
    epsilon profile (data.section15MaintrComponentStage_base_unmarked wf allC orientation A noTwo marks)

private theorem source_result_outputs {M : RawIncidence} {S T : Finset M.Atom}
    (equal : S = T) (result : M.ToyCutMainResult S) :
    (equal ▸ result).outputs = result.outputs := by
  subst T
  rfl

/-- The reader-decorated list is exactly the already constructed actual
core output list, in order, including both outputs of every greedy triple. -/
theorem section15MaintrWeakCoreReadOutputs_forget
    (w : data.incidence.Section15TransversalWitness A) (full : data.incidence.IsFull)
    (connected : (data.incidence.bondSimpleGraph A).Preconnected)
    (upper : (data.incidence.section15XPlus orientation A).Nonempty) :
    (data.section15MaintrWeakCoreReadOutputs wf allC orientation A noTwo d profile).map Sigma.fst =
      (data.section15MaintrUpCoreActual wf allC orientation w full noTwo connected upper
        (data.incidence.section15WeakMarks orientation profile)).outputs := by
  let marks := data.incidence.section15WeakMarks orientation profile
  let state := (data.section15MaintrComponentStage wf allC orientation A noTwo marks).finalState
  let reader := data.section15MaintrWeakComponentReader wf allC orientation A noTwo marks d
  let run := (data.incidence.section15MaintrCoreExecution_spec A
    (data.incidence.section15XPlus orientation A) state.remaining).1
  unfold section15MaintrUpCoreActual
  rw [source_result_outputs]
  exact run.weak_readers_forget allC state.data state.wellFormed state.stateMap d reader.read

/-- Every actual complete B output has its own literal composed source
reader in the unchanged ordered output list, and is physically good on
that reader's image of the original weak cell. No goodness premise occurs. -/
theorem section15MaintrUpCore_actual_weak_goodThirtyThreeB
    (w : data.incidence.Section15TransversalWitness A) (full : data.incidence.IsFull)
    (connected : (data.incidence.bondSimpleGraph A).Preconnected)
    (upper : (data.incidence.section15XPlus orientation A).Nonempty) (epsilon : ℝ)
    (output : MoleculeData)
    (member : output ∈
      (data.section15MaintrUpCoreActual wf allC orientation w full noTwo connected upper
        (data.incidence.section15WeakMarks orientation profile)).outputs)
    (shape : output.incidence.PieceIsThirtyThreeB Finset.univ Finset.univ) :
    ∃ reader : Definition73AllEdgeRealAssociatedVariables d data.incidence →
        Definition73AllEdgeRealAssociatedVariables d output.incidence,
      (⟨output, reader⟩ : ToyCutReadOutput data.incidence d) ∈
        data.section15MaintrWeakCoreReadOutputs wf allC orientation A noTwo d profile ∧
      output.incidence.ToyGoodThirtyThreeB d epsilon
        (reader '' data.incidence.section15WeakCell orientation d epsilon profile)
        Finset.univ Finset.univ := by
  rw [← data.section15MaintrWeakCoreReadOutputs_forget wf allC orientation A noTwo d profile
    w full connected upper] at member
  obtain ⟨decorated, chosen, equal⟩ := List.mem_map.mp member
  subst output
  exact ⟨decorated.2, chosen,
    data.section15MaintrWeakCoreReadOutputs_good wf allC orientation A noTwo d profile
      w full epsilon decorated chosen shape⟩

/-- The complete Option-2 output list has no B outputs outside the core.
Thus every actual B output has a literal original-coordinate reader and
satisfies Definition 9.4 on the same weak cell. The geometric attachment
condition is the normalized upper transversal property, not a goodness
or output-classification premise. -/
theorem section15MaintrUpOptionTwo_actual_weak_goodThirtyThreeB
    (w : data.incidence.Section15TransversalWitness A) (full : data.incidence.IsFull)
    (connected : (data.incidence.bondSimpleGraph A).Preconnected)
    (upper : (data.incidence.section15XPlus orientation A).Nonempty)
    (wholeConnected : (data.incidence.bondSimpleGraph Finset.univ).Preconnected)
    (nonempty : A.Nonempty)
    (attached : ∀ a : data.incidence.AtomIn w.plus, ∃ b : data.incidence.AtomIn w.plus, ∃ c ∈ A,
      data.incidence.SameBondComponentWithin w.plus a b ∧ data.incidence.Parent b.1 c)
    (epsilon : ℝ) (output : MoleculeData)
    (member : output ∈
      (data.section15MaintrUpOptionTwoExecution wf allC orientation w full noTwo connected upper
        (data.incidence.section15WeakMarks orientation profile)).outputs)
    (shape : output.incidence.PieceIsThirtyThreeB Finset.univ Finset.univ) :
    ∃ reader : Definition73AllEdgeRealAssociatedVariables d data.incidence →
        Definition73AllEdgeRealAssociatedVariables d output.incidence,
      (⟨output, reader⟩ : ToyCutReadOutput data.incidence d) ∈
        data.section15MaintrWeakCoreReadOutputs wf allC orientation A noTwo d profile ∧
      output.incidence.ToyGoodThirtyThreeB d epsilon
        (reader '' data.incidence.section15WeakCell orientation d epsilon profile)
        Finset.univ Finset.univ :=
  data.section15MaintrUpCore_actual_weak_goodThirtyThreeB wf allC orientation A noTwo d profile
    w full connected upper epsilon output
    (data.section15MaintrUpOptionTwo_thirtyThreeB_mem_core wf allC orientation w full noTwo
      connected upper (data.incidence.section15WeakMarks orientation profile)
      wholeConnected nonempty attached member shape) shape

end
end Boltzmann.Molecule.MoleculeData
