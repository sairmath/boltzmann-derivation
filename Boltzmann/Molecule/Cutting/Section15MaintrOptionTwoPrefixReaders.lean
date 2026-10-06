module

public import Boltzmann.Molecule.Cutting.Section15MaintrComponentReaders

/-!
# Actual Option 2 prefix lists with one reader per original output position

Source: Definition 15.9 Option 2(1)--(2), page 184, and its dual.
Both original preprocessing action lists start at the identity reader.
The componentwise stage follows that same saved outer reader. Exact list
identities retain duplicate data values at distinct positions and every
inner atomless residual; no membership-based choice of readers is used.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

theorem section15Read_mainResult_transport_outputs {M : RawIncidence}
    {S T : Finset M.Atom} (equal : S = T) (result : M.ToyCutMainResult S) :
    (equal ▸ result).outputs = result.outputs := by
  subst T
  rfl

end Boltzmann.Molecule.RawIncidence

namespace Boltzmann.Molecule.MoleculeData
open RawIncidence
noncomputable section

variable (data : MoleculeData) (wf : data.WellFormed) (allC : data.IsCMolecule)
  (orientation : data.incidence.BondOrientationWellFormed)
  (A : Finset data.incidence.Atom) (noTwo : data.incidence.NoTwoOvSegments)
  (extraMarks : Finset data.incidence.Atom) (d : ℕ)

/-- Actual MAINTRUP preprocessing and per-component DOWN reader lists. -/
def section15MaintrUpPrefixReadLists :
    List (ToyCutReadOutput data.incidence d) × List (ToyCutReadOutput data.incidence d) :=
  let initial := data.incidence.toyCutMainActionsReaders allC Finset.univ data wf
    data.incidence.toyCutInitialStateMap
    ((data.incidence.section15MaintrPreprocessCuts orientation A).map ToyMainAction.upperSingle)
    data.incidence d id
  let components := data.incidence.section15MaintrComponentReadLists data.layers
    wf.linePathWellFormed allC (data.incidence.section15FeedbackVertexSet orientation A ∪ extraMarks)
    .down d (data.section15MaintrComponentInitialState wf allC orientation A noTwo)
    (data.section15MaintrWeakPreprocessReader wf allC orientation A d)
    (data.incidence.section15MaintrComponents
      (A ∩ (data.incidence.section15MaintrPreprocess orientation A).2))
  (initial.1 ++ components.1, components.2)

/-- Exact original preprocessing/componentwise output and residual lists. -/
theorem section15MaintrUpPrefixReadLists_forget :
    let read := data.section15MaintrUpPrefixReadLists wf allC orientation A noTwo extraMarks d
    let actual := data.section15MaintrComponentPrefix wf allC orientation A noTwo extraMarks
    read.1.map Sigma.fst = actual.outputs ∧ read.2.map Sigma.fst = actual.sweepRemainders := by
  have initial := congrArg Prod.fst (data.incidence.toyCutMainActionsReaders_forget
    allC Finset.univ data wf data.incidence.toyCutInitialStateMap
    ((data.incidence.section15MaintrPreprocessCuts orientation A).map ToyMainAction.upperSingle)
    data.incidence d id)
  have components := data.incidence.section15MaintrComponentReadLists_down_forget data.layers
    wf.linePathWellFormed allC (data.incidence.section15FeedbackVertexSet orientation A ∪ extraMarks)
    d (data.section15MaintrComponentInitialState wf allC orientation A noTwo)
    (data.section15MaintrWeakPreprocessReader wf allC orientation A d)
    (data.incidence.section15MaintrComponents
      (A ∩ (data.incidence.section15MaintrPreprocess orientation A).2))
  dsimp only at initial components
  dsimp only [section15MaintrUpPrefixReadLists, section15MaintrComponentPrefix]
  rw [List.map_append, initial, components.1, components.2]
  unfold section15MaintrPreprocessExecution section15MaintrPreprocess_actual_replay
  rw [section15Read_mainResult_transport_outputs]
  exact ⟨rfl, rfl⟩

/-- Actual MAINTRDN preprocessing and per-component UP reader lists. -/
def section15MaintrDnPrefixReadLists :
    List (ToyCutReadOutput data.incidence d) × List (ToyCutReadOutput data.incidence d) :=
  let initial := data.incidence.toyCutMainActionsReaders allC Finset.univ data wf
    data.incidence.toyCutInitialStateMap
    ((data.incidence.section15MaintrDnPreprocessCuts orientation A).map ToyMainAction.upperSingle)
    data.incidence d id
  let components := data.incidence.section15MaintrComponentReadLists data.layers
    wf.linePathWellFormed allC (data.incidence.section15FeedbackVertexSet orientation A ∪ extraMarks)
    .up d (data.section15MaintrDnComponentInitialState wf allC orientation A noTwo)
    (data.section15MaintrDnPreprocessReader wf allC orientation A d)
    (data.incidence.section15MaintrComponents
      (A ∩ (data.incidence.section15MaintrDnPreprocess orientation A).2))
  (initial.1 ++ components.1, components.2)

/-- The dual forget identity keeps MAINTRDN's actual UP residuals and list order. -/
theorem section15MaintrDnPrefixReadLists_forget :
    let read := data.section15MaintrDnPrefixReadLists wf allC orientation A noTwo extraMarks d
    let initial := data.section15MaintrDnPreprocessExecution wf allC orientation A
    let components := data.section15MaintrDnComponentStage wf allC orientation A noTwo extraMarks
    read.1.map Sigma.fst = initial.outputs ++ components.outputs ∧
      read.2.map Sigma.fst = components.sweepRemainders := by
  have initial := congrArg Prod.fst (data.incidence.toyCutMainActionsReaders_forget
    allC Finset.univ data wf data.incidence.toyCutInitialStateMap
    ((data.incidence.section15MaintrDnPreprocessCuts orientation A).map ToyMainAction.upperSingle)
    data.incidence d id)
  have components := data.incidence.section15MaintrComponentReadLists_up_forget data.layers
    wf.linePathWellFormed allC (data.incidence.section15FeedbackVertexSet orientation A ∪ extraMarks)
    d (data.section15MaintrDnComponentInitialState wf allC orientation A noTwo)
    (data.section15MaintrDnPreprocessReader wf allC orientation A d)
    (data.incidence.section15MaintrComponents
      (A ∩ (data.incidence.section15MaintrDnPreprocess orientation A).2))
  dsimp only at initial components
  dsimp only [section15MaintrDnPrefixReadLists]
  rw [List.map_append, initial, components.1, components.2]
  unfold section15MaintrDnPreprocessExecution
  rw [section15Read_mainResult_transport_outputs]
  exact ⟨rfl, rfl⟩

end
end Boltzmann.Molecule.MoleculeData
