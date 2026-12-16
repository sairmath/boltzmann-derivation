module

public import Boltzmann.Molecule.Cutting.Section15MaintrOptionTwoDnReaders
public import Boltzmann.Molecule.Cutting.Section15MaintrWeakGoodnessSource
public import Boltzmann.Molecule.Cutting.Section15MaintrDnWeakGoodnessSource

/-!
# Actual per-position B goodness on both complete Option 2 reader lists

Source: arXiv:2408.07818v3, Proposition 15.10(2), pages 184--185.
The exact decorated append decomposition is used to exclude B shapes at
preprocessing, componentwise and terminal positions. A surviving B output
is the SAME dependent pair of complete data and original-coordinate reader
in the core list. The existing core theorem then proves goodness on that
particular reader's image of the original weak cell.

No reader is chosen by equality of MoleculeData values. Repeated output
values retain their own list positions and readers. The final get-index
statements quantify over every actual output position. These results do
not classify separate native components or claim the full Proposition
15.10 count bound; original fullness, NoTwo, connectedness and normalized
transversal attachment hypotheses are unchanged.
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
  (wholeConnected : (data.incidence.bondSimpleGraph Finset.univ).Preconnected)
  (nonempty : A.Nonempty) (extraMarks : Finset data.incidence.Atom) (d : ℕ)

/-- The actual UP core is an ordered decorated sublist of the full execution. -/
theorem section15MaintrUpCoreReadOutputs_sublist
    (upper : (data.incidence.section15XPlus orientation A).Nonempty) :
    List.Sublist (data.section15MaintrUpCoreReadOutputs wf allC orientation noTwo extraMarks d (A := A))
      (data.section15MaintrUpOptionTwoReadResult wf allC orientation w full noTwo connected upper extraMarks d).outputs := by
  change List.Sublist _ ((_ ++ _) ++ _)
  exact (List.sublist_append_right _ _).trans (List.sublist_append_left _ _)

/-- The actual original-data DN core is an ordered decorated sublist. -/
theorem section15MaintrDnCoreReadOutputs_sublist
    (lower : (data.incidence.section15XMinus orientation A).Nonempty) :
    List.Sublist (data.section15MaintrDnCoreReadOutputs wf allC orientation noTwo extraMarks d (A := A))
      (data.section15MaintrDnOptionTwoReadResult wf allC orientation w full noTwo connected lower extraMarks d).outputs := by
  change List.Sublist _ ((_ ++ _) ++ _)
  exact (List.sublist_append_right _ _).trans (List.sublist_append_left _ _)

include wholeConnected nonempty

/-- Exact decorated membership: both actual carrier and its particular reader
belong to the core. No reader is selected by equality of molecule values. -/
theorem section15MaintrUpOptionTwoRead_B_mem_core
    (upper : (data.incidence.section15XPlus orientation A).Nonempty)
    (attached : ∀ a : data.incidence.AtomIn w.plus, ∃ b : data.incidence.AtomIn w.plus, ∃ c ∈ A,
      data.incidence.SameBondComponentWithin w.plus a b ∧ data.incidence.Parent b.1 c)
    (output : ToyCutReadOutput data.incidence d)
    (member : output ∈
      (data.section15MaintrUpOptionTwoReadResult wf allC orientation w full noTwo connected upper extraMarks d).outputs)
    (shape : output.1.incidence.PieceIsThirtyThreeB Finset.univ Finset.univ) :
    output ∈ data.section15MaintrUpCoreReadOutputs wf allC orientation noTwo extraMarks d (A := A) := by
  let core := data.section15MaintrUpCoreActual wf allC orientation w full noTwo connected upper extraMarks
  let S := (data.section15MaintrComponentStage wf allC orientation A noTwo extraMarks).finalState.remaining \
    (A ∪ data.incidence.section15XPlus orientation A)
  let reader := data.section15MaintrUpCoreReader wf allC orientation w full noTwo connected extraMarks d upper
  have terminal := congrArg Prod.fst
    (data.incidence.section15MacroFinishReaders_forget allC S core.remainder core.remainderWellFormed
      core.stateMap [(w.plus, .up)] .down data.incidence d reader.read)
  dsimp only [Section15MacroReadResult.forget, Section15MacroSweepResult.dataFields] at terminal
  change output ∈ (_ ++ _) ++ _ at member
  rcases List.mem_append.mp member with earlier | last
  · rcases List.mem_append.mp earlier with first | central
    · have original := List.mem_map_of_mem (f := Sigma.fst) first
      rw [(data.section15MaintrUpPrefixReadLists_forget wf allC orientation A noTwo extraMarks d).1] at original
      change output.1 ∈ _ ++ _ at original
      rcases List.mem_append.mp original with pre | component
      · exact False.elim (((data.section15MaintrPreprocess_actual_shapes_four_le
          wf allC orientation w full).1 output.1 pre).2.1 shape)
      · exact False.elim ((data.section15MaintrComponentStage_actual_shapes wf allC orientation noTwo
          extraMarks full w output.1 component).2.1 shape)
    · exact central
  · have original := List.mem_map_of_mem (f := Sigma.fst) last
    rw [terminal] at original
    exact False.elim ((data.section15MaintrUp_terminal_outputs wf allC orientation w full noTwo extraMarks
      connected upper wholeConnected nonempty attached output.1 original).2.2.1 shape)

/-- Original-cell goodness for the very reader stored at each full-list B output. -/
theorem section15MaintrUpOptionTwoRead_B_good
    (upper : (data.incidence.section15XPlus orientation A).Nonempty)
    (attached : ∀ a : data.incidence.AtomIn w.plus, ∃ b : data.incidence.AtomIn w.plus, ∃ c ∈ A,
      data.incidence.SameBondComponentWithin w.plus a b ∧ data.incidence.Parent b.1 c)
    (profile : data.incidence.Section15WeakTest orientation A → Bool) (epsilon : ℝ)
    (output : ToyCutReadOutput data.incidence d)
    (member : output ∈
      (data.section15MaintrUpOptionTwoReadResult wf allC orientation w full noTwo connected upper
        (data.incidence.section15WeakMarks orientation profile) d).outputs)
    (shape : output.1.incidence.PieceIsThirtyThreeB Finset.univ Finset.univ) :
    output.1.incidence.ToyGoodThirtyThreeB d epsilon
      (output.2 '' data.incidence.section15WeakCell orientation d epsilon profile)
      Finset.univ Finset.univ := by
  have core := data.section15MaintrUpOptionTwoRead_B_mem_core wf allC orientation w full noTwo
    connected wholeConnected nonempty (data.incidence.section15WeakMarks orientation profile) d
    upper attached output member shape
  exact data.section15MaintrWeakCoreReadOutputs_good wf allC orientation A noTwo d profile w full epsilon
    output core shape

/-- The dual locates the exact original-data decorated output in its core. -/
theorem section15MaintrDnOptionTwoRead_B_mem_core
    (lower : (data.incidence.section15XMinus orientation A).Nonempty)
    (attached : ∀ a : data.incidence.AtomIn w.minus, ∃ b : data.incidence.AtomIn w.minus, ∃ c ∈ A,
      data.incidence.SameBondComponentWithin w.minus a b ∧ data.incidence.Parent c b.1)
    (output : ToyCutReadOutput data.incidence d)
    (member : output ∈
      (data.section15MaintrDnOptionTwoReadResult wf allC orientation w full noTwo connected lower extraMarks d).outputs)
    (shape : output.1.incidence.PieceIsThirtyThreeB Finset.univ Finset.univ) :
    output ∈ data.section15MaintrDnCoreReadOutputs wf allC orientation noTwo extraMarks d (A := A) := by
  let core := data.section15MaintrDnCoreActual wf allC orientation w full noTwo connected lower extraMarks
  let S := (data.section15MaintrDnComponentStage wf allC orientation A noTwo extraMarks).finalState.remaining \
    (A ∪ data.incidence.section15XMinus orientation A)
  let reader := data.section15MaintrDnCoreReader wf allC orientation w full noTwo connected extraMarks d lower
  have terminal := congrArg Prod.fst
    (data.incidence.section15MacroFinishReaders_forget allC S core.remainder core.remainderWellFormed
      core.stateMap [(w.minus, .down)] .up data.incidence d reader.read)
  dsimp only [Section15MacroReadResult.forget, Section15MacroSweepResult.dataFields] at terminal
  change output ∈ (_ ++ _) ++ _ at member
  rcases List.mem_append.mp member with earlier | last
  · rcases List.mem_append.mp earlier with first | central
    · have original := List.mem_map_of_mem (f := Sigma.fst) first
      rw [(data.section15MaintrDnPrefixReadLists_forget wf allC orientation A noTwo extraMarks d).1] at original
      rcases List.mem_append.mp original with pre | component
      · exact False.elim (((data.section15MaintrDnPreprocess_actual_shapes_four_le
          wf allC orientation w full).1 output.1 pre).2.1 shape)
      · exact False.elim ((data.section15MaintrDnComponentStage_actual_shapes wf allC orientation noTwo
          extraMarks full w output.1 component).2.1 shape)
    · exact central
  · have original := List.mem_map_of_mem (f := Sigma.fst) last
    rw [terminal] at original
    exact False.elim ((data.section15MaintrDn_terminal_outputs wf allC orientation w full noTwo extraMarks
      connected lower wholeConnected nonempty attached output.1 original).2.2.1 shape)

/-- The MAINTRDN reader at each actual full-list B output is good on the
same original weak cell; no reversed molecule or chosen substitute reader. -/
theorem section15MaintrDnOptionTwoRead_B_good
    (lower : (data.incidence.section15XMinus orientation A).Nonempty)
    (attached : ∀ a : data.incidence.AtomIn w.minus, ∃ b : data.incidence.AtomIn w.minus, ∃ c ∈ A,
      data.incidence.SameBondComponentWithin w.minus a b ∧ data.incidence.Parent c b.1)
    (profile : data.incidence.Section15WeakTest orientation A → Bool) (epsilon : ℝ)
    (output : ToyCutReadOutput data.incidence d)
    (member : output ∈
      (data.section15MaintrDnOptionTwoReadResult wf allC orientation w full noTwo connected lower
        (data.incidence.section15WeakMarks orientation profile) d).outputs)
    (shape : output.1.incidence.PieceIsThirtyThreeB Finset.univ Finset.univ) :
    output.1.incidence.ToyGoodThirtyThreeB d epsilon
      (output.2 '' data.incidence.section15WeakCell orientation d epsilon profile)
      Finset.univ Finset.univ := by
  have core := data.section15MaintrDnOptionTwoRead_B_mem_core wf allC orientation w full noTwo
    connected wholeConnected nonempty (data.incidence.section15WeakMarks orientation profile) d
    lower attached output member shape
  exact data.section15MaintrDnWeakCoreReadOutputs_good wf allC orientation A noTwo d profile w full epsilon
    output core shape

/-- Every actual MAINTRUP output position uses its own stored source reader. -/
theorem section15MaintrUpOptionTwoRead_get_B_good
    (upper : (data.incidence.section15XPlus orientation A).Nonempty)
    (attached : ∀ a : data.incidence.AtomIn w.plus, ∃ b : data.incidence.AtomIn w.plus, ∃ c ∈ A,
      data.incidence.SameBondComponentWithin w.plus a b ∧ data.incidence.Parent b.1 c)
    (profile : data.incidence.Section15WeakTest orientation A → Bool) (epsilon : ℝ) :
    let outputs := (data.section15MaintrUpOptionTwoReadResult wf allC orientation w full noTwo connected upper
      (data.incidence.section15WeakMarks orientation profile) d).outputs
    ∀ i : Fin outputs.length,
      (outputs.get i).1.incidence.PieceIsThirtyThreeB Finset.univ Finset.univ →
      (outputs.get i).1.incidence.ToyGoodThirtyThreeB d epsilon
        ((outputs.get i).2 '' data.incidence.section15WeakCell orientation d epsilon profile)
        Finset.univ Finset.univ := by
  dsimp only
  intro i shape
  exact data.section15MaintrUpOptionTwoRead_B_good wf allC orientation w full noTwo
    connected wholeConnected nonempty d upper attached profile epsilon _ (List.get_mem _ i) shape

/-- Every actual MAINTRDN output position keeps its original-data reader. -/
theorem section15MaintrDnOptionTwoRead_get_B_good
    (lower : (data.incidence.section15XMinus orientation A).Nonempty)
    (attached : ∀ a : data.incidence.AtomIn w.minus, ∃ b : data.incidence.AtomIn w.minus, ∃ c ∈ A,
      data.incidence.SameBondComponentWithin w.minus a b ∧ data.incidence.Parent c b.1)
    (profile : data.incidence.Section15WeakTest orientation A → Bool) (epsilon : ℝ) :
    let outputs := (data.section15MaintrDnOptionTwoReadResult wf allC orientation w full noTwo connected lower
      (data.incidence.section15WeakMarks orientation profile) d).outputs
    ∀ i : Fin outputs.length,
      (outputs.get i).1.incidence.PieceIsThirtyThreeB Finset.univ Finset.univ →
      (outputs.get i).1.incidence.ToyGoodThirtyThreeB d epsilon
        ((outputs.get i).2 '' data.incidence.section15WeakCell orientation d epsilon profile)
        Finset.univ Finset.univ := by
  dsimp only
  intro i shape
  exact data.section15MaintrDnOptionTwoRead_B_good wf allC orientation w full noTwo
    connected wholeConnected nonempty d lower attached profile epsilon _ (List.get_mem _ i) shape

end
end Boltzmann.Molecule.MoleculeData
