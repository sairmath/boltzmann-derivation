module

public import Boltzmann.Molecule.Cutting.Section15MaintrSelectiveDnEndpoint
public import Boltzmann.Molecule.Cutting.Section15MaintrOptionTwoNativeInventoryDnTree

/-!
# Selective MAINTRDN ends at the original terminal reader

Source: dual Definition 15.9 Option 2 and Definition 8.16. Original
outer cut records have the same saved dependent molecule-reader pair
as the chosen DN executor. Its unchanged original free-DOWN/direct-UP
terminal tree is therefore rooted at the selective trace endpoint.
Every real terminal leaf and reader is preserved, including residuals.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData
noncomputable section
open Classical RawIncidence

variable (data : MoleculeData) (wf : data.WellFormed) (allC : data.IsCMolecule)
  (orientation : data.incidence.BondOrientationWellFormed)
  {A : Finset data.incidence.Atom} (w : data.incidence.Section15TransversalWitness A)
  (full : data.incidence.IsFull) (noTwo : data.incidence.NoTwoOvSegments)
  (connected : (data.incidence.bondSimpleGraph A).Preconnected)
  (marks : Finset data.incidence.Atom) (d : ℕ)
  (lower : (data.incidence.section15XMinus orientation A).Nonempty)

/-- Exact original Sigma-reader equality for the chosen DN core. -/
theorem section15MaintrSelectiveDn_core_endpoint :
    let state := (data.section15MaintrDnComponentStage wf allC orientation A noTwo marks).finalState
    let reader := data.section15MaintrDnComponentReader wf allC orientation A noTwo marks d
    let steps := (data.incidence.toyReverse.section15MaintrCoreExecution A
      (data.incidence.section15XMinus orientation A) state.remaining).1
    data.incidence.section15TraceFixedEndpoint data.layers d allC state.remaining
        (steps.map fun entry => (entry.1, (data.incidence.section15UnreverseAction entry.2).atoms))
        state.data state.wellFormed state.stateMap reader =
      (⟨(data.section15MaintrDnCoreActual wf allC orientation w full noTwo connected lower marks).remainder,
        (data.section15MaintrDnCoreReader wf allC orientation w full noTwo connected marks d lower).read⟩ :
          ToyCutReadOutput data.incidence d) := by
  dsimp only
  let state := (data.section15MaintrDnComponentStage wf allC orientation A noTwo marks).finalState
  let reader := data.section15MaintrDnComponentReader wf allC orientation A noTwo marks d
  have run := (data.incidence.toyReverse.section15MaintrCoreExecution_spec A
    (data.incidence.section15XMinus orientation A) state.remaining).1
  exact (section15MaintrSelectiveDn_fixed_endpoint run data.layers d allC
    state.data state.wellFormed state.stateMap reader).trans
      (data.section15MaintrDnCoreReader_pair wf allC orientation w full noTwo connected marks d lower).symm

/-- The same original terminal tree accepted at the record endpoint
returned by selective DN repair, with no reversed physical output. -/
def section15MaintrSelectiveDn_tailTree :
    let state := (data.section15MaintrDnComponentStage wf allC orientation A noTwo marks).finalState
    let reader := data.section15MaintrDnComponentReader wf allC orientation A noTwo marks d
    let steps := (data.incidence.toyReverse.section15MaintrCoreExecution A
      (data.incidence.section15XMinus orientation A) state.remaining).1
    Section15NativeCutTree data.incidence d
      (data.incidence.section15TraceFixedEndpoint data.layers d allC state.remaining
        (steps.map fun entry => (entry.1, (data.incidence.section15UnreverseAction entry.2).atoms))
        state.data state.wellFormed state.stateMap reader) :=
  Eq.mp (congrArg (Section15NativeCutTree data.incidence d)
    (data.section15MaintrSelectiveDn_core_endpoint wf allC orientation w full noTwo connected marks d lower).symm)
    (data.section15MaintrDnTerminalNativeTree wf allC orientation noTwo marks d w full connected lower)

private theorem cast_leaves {source : RawIncidence} {n : ℕ}
    {first second : ToyCutReadOutput source n} (equal : first = second)
    (tree : Section15NativeCutTree source n first) :
    (Eq.mp (congrArg (Section15NativeCutTree source n) equal) tree).leaves = tree.leaves := by
  subst second
  rfl

/-- The original terminal leaf sequence and readers are unchanged. -/
theorem section15MaintrSelectiveDn_tailTree_leaves :
    (data.section15MaintrSelectiveDn_tailTree wf allC orientation w full noTwo connected marks d lower).leaves =
      (data.section15MaintrDnTerminalNativeTree wf allC orientation noTwo marks d w full connected lower).leaves :=
  cast_leaves
    (data.section15MaintrSelectiveDn_core_endpoint wf allC orientation w full noTwo connected marks d lower).symm
    (data.section15MaintrDnTerminalNativeTree wf allC orientation noTwo marks d w full connected lower)

end
end Boltzmann.Molecule.MoleculeData
