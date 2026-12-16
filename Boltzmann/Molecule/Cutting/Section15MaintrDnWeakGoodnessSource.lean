module

public import Boltzmann.Molecule.Cutting.Section15MaintrDnWeakGoodnessRun
public import Boltzmann.Molecule.Cutting.Section15MaintrWeakGoodnessPrefixReader
public import Boltzmann.Molecule.Cutting.Section15MaintrDnCountsActual

/-!
# Source-derived actual MAINTRDN B-output goodness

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
def section15MaintrDnWeakCoreReadOutputs : List (ToyCutReadOutput data.incidence d) :=
  let marks := data.incidence.section15WeakMarks orientation profile
  let state := (data.section15MaintrDnComponentStage wf allC orientation A noTwo marks).finalState
  let reader := data.section15MaintrDnComponentReader wf allC orientation A noTwo marks d
  let steps := (data.incidence.toyReverse.section15MaintrCoreExecution A
    (data.incidence.section15XMinus orientation A) state.remaining).1
  (data.incidence.toyCutMainActionsReaders allC state.remaining state.data state.wellFormed
    state.stateMap (data.incidence.section15MaintrDnOriginalActions steps) data.incidence d reader.read).1

/-- The actual native-carrier B predicate is good on its exact original
cell image. All initial port, layer, seed and mark properties are derived
from the source and its constructed prefix, rather than supplied. -/
theorem section15MaintrDnWeakCoreReadOutputs_good
    (w : data.incidence.Section15TransversalWitness A) (full : data.incidence.IsFull)
    (epsilon : ℝ) :
    ∀ output ∈ data.section15MaintrDnWeakCoreReadOutputs wf allC orientation A noTwo d profile,
      output.1.incidence.PieceIsThirtyThreeB Finset.univ Finset.univ →
        output.1.incidence.ToyGoodThirtyThreeB d epsilon
          (output.2 '' data.incidence.section15WeakCell orientation d epsilon profile)
          Finset.univ Finset.univ := by
  let marks := data.incidence.section15WeakMarks orientation profile
  let state := (data.section15MaintrDnComponentStage wf allC orientation A noTwo marks).finalState
  let reader := data.section15MaintrDnComponentReader wf allC orientation A noTwo marks d
  let M := data.incidence
  let steps := (M.toyReverse.section15MaintrCoreExecution A (M.section15XMinus orientation A) state.remaining).1
  let fin := (M.toyReverse.section15MaintrCoreExecution A (M.section15XMinus orientation A) state.remaining).2
  have run : M.toyReverse.Section15MaintrUpCoreRun (M.toyReverse_bondOrientation orientation)
      A state.remaining steps fin := by
    change M.toyReverse.Section15MaintrCoreRun A
      (M.toyReverse.section15XPlus (M.toyReverse_bondOrientation orientation) A) _ _ _
    rw [M.section15MaintrDn_reverse_XPlus orientation A]
    exact (M.toyReverse.section15MaintrCoreExecution_spec A (M.section15XMinus orientation A) state.remaining).1
  have seed : Disjoint state.remaining
      (M.toyReverse.section15XPlusZero (M.toyReverse_bondOrientation orientation) A) := by
    rw [M.section15Reverse_XPlusZero orientation A]
    exact data.section15MaintrDnCore_initial_seedGone wf allC orientation noTwo marks
  have noTop : M.toyReverse.NoCTopFixedEndIn state.remaining
      (state.remaining ∩ M.toyReverse.section15XPlus (M.toyReverse_bondOrientation orientation) A) := by
    rw [M.section15MaintrDn_reverse_XPlus orientation A]
    exact (M.toyReverse_noCTopFixedEndIn allC _ _).mpr
      (data.section15MaintrDnCore_initial_lower_noBottom wf allC orientation noTwo marks w full)
  exact section15MaintrDnCoreRun_actual_weak_goodThirtyThreeB wf.linePathWellFormed wf.parentAcyclic allC noTwo
    wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts orientation w run seed noTop
    state.data state.wellFormed state.stateMap data.layers d reader.read reader.port reader.layer
    epsilon profile (data.section15MaintrDnComponentStage_base_unmarked wf allC orientation noTwo marks)

private theorem source_result_outputs {M : RawIncidence} {S T : Finset M.Atom}
    (equal : S = T) (result : M.ToyCutMainResult S) :
    (equal ▸ result).outputs = result.outputs := by
  subst T
  rfl

/-- The reader-decorated list is exactly the already constructed actual
core output list, in order, including both outputs of every greedy triple. -/
theorem section15MaintrDnWeakCoreReadOutputs_forget
    (w : data.incidence.Section15TransversalWitness A) (full : data.incidence.IsFull)
    (connected : (data.incidence.bondSimpleGraph A).Preconnected)
    (lower : (data.incidence.section15XMinus orientation A).Nonempty) :
    (data.section15MaintrDnWeakCoreReadOutputs wf allC orientation A noTwo d profile).map Sigma.fst =
      (data.section15MaintrDnCoreActual wf allC orientation w full noTwo connected lower
        (data.incidence.section15WeakMarks orientation profile)).outputs := by
  let marks := data.incidence.section15WeakMarks orientation profile
  let state := (data.section15MaintrDnComponentStage wf allC orientation A noTwo marks).finalState
  let reader := data.section15MaintrDnComponentReader wf allC orientation A noTwo marks d
  let run := (data.incidence.toyReverse.section15MaintrCoreExecution_spec A
    (data.incidence.section15XMinus orientation A) state.remaining).1
  unfold section15MaintrDnCoreActual
  rw [source_result_outputs]
  exact section15MaintrDnCoreActualReplay_readers_forget allC run
    state.data state.wellFormed state.stateMap d reader.read

/-- Every actual complete B output has its own literal composed source
reader in the unchanged ordered output list, and is physically good on
that reader's image of the original weak cell. No goodness premise occurs. -/
theorem section15MaintrDnCore_actual_weak_goodThirtyThreeB
    (w : data.incidence.Section15TransversalWitness A) (full : data.incidence.IsFull)
    (connected : (data.incidence.bondSimpleGraph A).Preconnected)
    (lower : (data.incidence.section15XMinus orientation A).Nonempty) (epsilon : ℝ)
    (output : MoleculeData)
    (member : output ∈
      (data.section15MaintrDnCoreActual wf allC orientation w full noTwo connected lower
        (data.incidence.section15WeakMarks orientation profile)).outputs)
    (shape : output.incidence.PieceIsThirtyThreeB Finset.univ Finset.univ) :
    ∃ reader : Definition73AllEdgeRealAssociatedVariables d data.incidence →
        Definition73AllEdgeRealAssociatedVariables d output.incidence,
      (⟨output, reader⟩ : ToyCutReadOutput data.incidence d) ∈
        data.section15MaintrDnWeakCoreReadOutputs wf allC orientation A noTwo d profile ∧
      output.incidence.ToyGoodThirtyThreeB d epsilon
        (reader '' data.incidence.section15WeakCell orientation d epsilon profile)
        Finset.univ Finset.univ := by
  rw [← data.section15MaintrDnWeakCoreReadOutputs_forget wf allC orientation A noTwo d profile
    w full connected lower] at member
  obtain ⟨decorated, chosen, equal⟩ := List.mem_map.mp member
  subst output
  exact ⟨decorated.2, chosen,
    data.section15MaintrDnWeakCoreReadOutputs_good wf allC orientation A noTwo d profile
      w full epsilon decorated chosen shape⟩

/-- The complete Option-2 output list has no B outputs outside the core.
Thus every actual B output has a literal original-coordinate reader and
satisfies Definition 9.4 on the same weak cell. The geometric attachment
condition is the normalized lower transversal property, not a goodness
or output-classification premise. -/
theorem section15MaintrDnOptionTwo_actual_weak_goodThirtyThreeB
    (w : data.incidence.Section15TransversalWitness A) (full : data.incidence.IsFull)
    (connected : (data.incidence.bondSimpleGraph A).Preconnected)
    (lower : (data.incidence.section15XMinus orientation A).Nonempty)
    (wholeConnected : (data.incidence.bondSimpleGraph Finset.univ).Preconnected)
    (nonempty : A.Nonempty)
    (attached : ∀ a : data.incidence.AtomIn w.minus, ∃ b : data.incidence.AtomIn w.minus, ∃ c ∈ A,
      data.incidence.SameBondComponentWithin w.minus a b ∧ data.incidence.Parent c b.1)
    (epsilon : ℝ) (output : MoleculeData)
    (member : output ∈
      (data.section15MaintrDnOptionTwoExecution wf allC orientation w full noTwo connected lower
        (data.incidence.section15WeakMarks orientation profile)).outputs)
    (shape : output.incidence.PieceIsThirtyThreeB Finset.univ Finset.univ) :
    ∃ reader : Definition73AllEdgeRealAssociatedVariables d data.incidence →
        Definition73AllEdgeRealAssociatedVariables d output.incidence,
      (⟨output, reader⟩ : ToyCutReadOutput data.incidence d) ∈
        data.section15MaintrDnWeakCoreReadOutputs wf allC orientation A noTwo d profile ∧
      output.incidence.ToyGoodThirtyThreeB d epsilon
        (reader '' data.incidence.section15WeakCell orientation d epsilon profile)
        Finset.univ Finset.univ :=
  data.section15MaintrDnCore_actual_weak_goodThirtyThreeB wf allC orientation A noTwo d profile
    w full connected lower epsilon output
    (data.section15MaintrDnOptionTwo_thirtyThreeB_mem_core wf allC orientation w full noTwo
      connected lower (data.incidence.section15WeakMarks orientation profile)
      wholeConnected nonempty attached member shape) shape

end
end Boltzmann.Molecule.MoleculeData

