module

public import Boltzmann.Molecule.Cutting.Section15MaintrOptionTwoNativeInventoryReaderIdentity
public import Boltzmann.Molecule.Cutting.Section15MaintrOptionTwoCoreReaders

/-!
# Exact saved reader pairs at the actual Option 2 stage boundaries

Source: Definition 15.9 Option 2(1)--(4). Every identity includes the
original-source coordinate function. The dual component stage uses its
proved identical fixed trace, never a choice of a same-data reader.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData
open RawIncidence
noncomputable section

variable (data : MoleculeData) (wf : data.WellFormed) (allC : data.IsCMolecule)
  (orientation : data.incidence.BondOrientationWellFormed)

/-- The actual UP preprocessing saved leaf retains its precise reader. -/
theorem section15MaintrWeakPreprocessReader_pair (A : Finset data.incidence.Atom) (d : ℕ) :
    (⟨(data.section15MaintrPreprocessExecution wf allC orientation A).remainder,
      (data.section15MaintrWeakPreprocessReader wf allC orientation A d).read⟩ :
        ToyCutReadOutput data.incidence d) =
      (data.incidence.toyCutMainActionsReaders allC Finset.univ data wf
        data.incidence.toyCutInitialStateMap
        ((data.incidence.section15MaintrPreprocessCuts orientation A).map ToyMainAction.upperSingle)
        data.incidence d id).2 := by
  unfold section15MaintrPreprocessExecution section15MaintrPreprocess_actual_replay
    section15MaintrWeakPreprocessReader
  rw [Section15MaintrWeakReader.transport_pair]
  exact (data.section15MaintrWeakInitialReader d).mainActions_pair allC wf _

/-- The actual DN preprocessing saved leaf retains its own precise reader. -/
theorem section15MaintrDnPreprocessReader_pair (A : Finset data.incidence.Atom) (d : ℕ) :
    (⟨(data.section15MaintrDnPreprocessExecution wf allC orientation A).remainder,
      (data.section15MaintrDnPreprocessReader wf allC orientation A d).read⟩ :
        ToyCutReadOutput data.incidence d) =
      (data.incidence.toyCutMainActionsReaders allC Finset.univ data wf
        data.incidence.toyCutInitialStateMap
        ((data.incidence.section15MaintrDnPreprocessCuts orientation A).map ToyMainAction.upperSingle)
        data.incidence d id).2 := by
  unfold section15MaintrDnPreprocessExecution section15MaintrDnPreprocessReader
  rw [Section15MaintrWeakReader.transport_pair]
  exact (data.section15MaintrWeakInitialReader d).mainActions_pair allC wf _

private theorem state_reader_cast_pair {M : RawIncidence} {layers : LayerData M} {d : ℕ}
    {first last : M.Section15MaintrComponentState} (equal : first = last)
    (typeEqual : M.Section15MaintrWeakReader layers d last.remaining last.data last.stateMap =
      M.Section15MaintrWeakReader layers d first.remaining first.data first.stateMap)
    (reader : M.Section15MaintrWeakReader layers d first.remaining first.data first.stateMap) :
    (⟨last.data, (typeEqual.mpr reader).read⟩ : ToyCutReadOutput M d) =
      ⟨first.data, reader.read⟩ := by
  subst last
  rfl

/-- DN's actual component reader is the reader of the identical saved
fixed trace; free UP and DOWN output branches are not equated. -/
theorem section15MaintrDnComponentReader_pair
    (A : Finset data.incidence.Atom) (noTwo : data.incidence.NoTwoOvSegments)
    (marks : Finset data.incidence.Atom) (d : ℕ) :
    (⟨(data.section15MaintrDnComponentStage wf allC orientation A noTwo marks).finalState.data,
      (data.section15MaintrDnComponentReader wf allC orientation A noTwo marks d).read⟩ :
        ToyCutReadOutput data.incidence d) =
      (⟨(data.incidence.section15MaintrComponentExecute wf.linePathWellFormed allC
          (data.incidence.section15FeedbackVertexSet orientation A ∪ marks)
          (data.section15MaintrDnComponentInitialState wf allC orientation A noTwo)
          (data.incidence.section15MaintrComponents
            (A ∩ (data.incidence.section15MaintrDnPreprocess orientation A).2))).finalState.data,
        ((data.section15MaintrDnPreprocessReader wf allC orientation A d).components
          wf.linePathWellFormed allC (data.incidence.section15FeedbackVertexSet orientation A ∪ marks)
          (data.incidence.section15MaintrComponents
            (A ∩ (data.incidence.section15MaintrDnPreprocess orientation A).2))).read⟩ :
        ToyCutReadOutput data.incidence d) := by
  unfold section15MaintrDnComponentReader
  dsimp only
  apply state_reader_cast_pair
  exact (data.incidence.section15MaintrDnComponentExecute_fixed_trace
    wf.linePathWellFormed allC _ _ _).1.symm

variable {A : Finset data.incidence.Atom} (w : data.incidence.Section15TransversalWitness A)
  (full : data.incidence.IsFull) (noTwo : data.incidence.NoTwoOvSegments)
  (connected : (data.incidence.bondSimpleGraph A).Preconnected)
  (marks : Finset data.incidence.Atom) (d : ℕ)

/-- The saved UP core pair is exactly the final reader of its literal main actions. -/
theorem section15MaintrUpCoreReader_pair
    (upper : (data.incidence.section15XPlus orientation A).Nonempty) :
    let state := (data.section15MaintrComponentStage wf allC orientation A noTwo marks).finalState
    let reader := data.section15MaintrWeakComponentReader wf allC orientation A noTwo marks d
    (⟨(data.section15MaintrUpCoreActual wf allC orientation w full noTwo connected upper marks).remainder,
      (data.section15MaintrUpCoreReader wf allC orientation w full noTwo connected marks d upper).read⟩ :
        ToyCutReadOutput data.incidence d) =
      (data.incidence.toyCutMainActionsReaders allC state.remaining state.data state.wellFormed state.stateMap
        ((data.incidence.section15MaintrCoreExecution A
          (data.incidence.section15XPlus orientation A) state.remaining).1.map Prod.snd)
        data.incidence d reader.read).2 := by
  dsimp only
  unfold section15MaintrUpCoreActual section15MaintrCore_actual_replay section15MaintrUpCoreReader
  dsimp only [section15MaintrCore_actual_replay]
  rw [Section15MaintrWeakReader.transport_pair, Section15MaintrWeakReader.transport_pair]
  exact (data.section15MaintrWeakComponentReader wf allC orientation A noTwo marks d).mainActions_pair
    allC _ _

/-- DN's core pair comes from original-incidence cuts, not reversed physics. -/
theorem section15MaintrDnCoreReader_pair
    (lower : (data.incidence.section15XMinus orientation A).Nonempty) :
    let state := (data.section15MaintrDnComponentStage wf allC orientation A noTwo marks).finalState
    let reader := data.section15MaintrDnComponentReader wf allC orientation A noTwo marks d
    (⟨(data.section15MaintrDnCoreActual wf allC orientation w full noTwo connected lower marks).remainder,
      (data.section15MaintrDnCoreReader wf allC orientation w full noTwo connected marks d lower).read⟩ :
        ToyCutReadOutput data.incidence d) =
      (data.incidence.toyCutMainActionsReaders allC state.remaining state.data state.wellFormed state.stateMap
        (data.incidence.section15MaintrDnOriginalActions
          (data.incidence.toyReverse.section15MaintrCoreExecution A
            (data.incidence.section15XMinus orientation A) state.remaining).1)
        data.incidence d reader.read).2 := by
  dsimp only
  unfold section15MaintrDnCoreActual section15MaintrDnCoreActualReplay section15MaintrDnCoreReader
  dsimp only [section15MaintrDnCoreActualReplay]
  rw [Section15MaintrWeakReader.transport_pair, Section15MaintrWeakReader.transport_pair]
  exact (data.section15MaintrDnComponentReader wf allC orientation A noTwo marks d).mainActions_pair
    allC _ _

end
end Boltzmann.Molecule.MoleculeData
