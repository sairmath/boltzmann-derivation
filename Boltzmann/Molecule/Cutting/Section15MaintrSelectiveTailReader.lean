module

public import Boltzmann.Molecule.Cutting.Section15MaintrSelectiveEndpoint
public import Boltzmann.Molecule.Cutting.Section15MaintrOptionTwoNativeInventoryUpTree

/-!
# The selective MAINTRUP core ends at its genuine terminal reader

Source: Definition 15.9 Option 2 and Definition 8.16. The original
core-action records have precisely the same saved dependent molecule and
original-source reader as the existing actual core executor. Consequently
its unchanged terminal free-UP/direct-DOWN tree can be rooted at that
record endpoint. Transport preserves every ordered leaf and reader.
No repaired core, output qualification or gain is assumed or constructed
here; this is only the exact bounded continuation interface.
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
  (upper : (data.incidence.section15XPlus orientation A).Nonempty)

/-- Exact Sigma-reader equality at the end of the chosen actual core. -/
theorem section15MaintrSelectiveUp_core_endpoint :
    let state := (data.section15MaintrComponentStage wf allC orientation A noTwo marks).finalState
    let reader := data.section15MaintrWeakComponentReader wf allC orientation A noTwo marks d
    let steps := (data.incidence.section15MaintrCoreExecution A
      (data.incidence.section15XPlus orientation A) state.remaining).1
    data.incidence.section15TraceFixedEndpoint data.layers d allC state.remaining
        (steps.map fun entry => (entry.1, entry.2.atoms)) state.data state.wellFormed state.stateMap reader =
      (⟨(data.section15MaintrUpCoreActual wf allC orientation w full noTwo connected upper marks).remainder,
        (data.section15MaintrUpCoreReader wf allC orientation w full noTwo connected marks d upper).read⟩ :
          ToyCutReadOutput data.incidence d) := by
  dsimp only
  let state := (data.section15MaintrComponentStage wf allC orientation A noTwo marks).finalState
  let reader := data.section15MaintrWeakComponentReader wf allC orientation A noTwo marks d
  have run := (data.incidence.section15MaintrCoreExecution_spec A
    (data.incidence.section15XPlus orientation A) state.remaining).1
  exact (run.fixed_endpoint data.layers d allC state.data state.wellFormed state.stateMap reader).trans
    (data.section15MaintrUpCoreReader_pair wf allC orientation w full noTwo connected marks d upper).symm

/-- The SAME actual terminal tree, now accepted at the original-record
endpoint returned by selective repair. -/
def section15MaintrSelectiveUp_tailTree :
    let state := (data.section15MaintrComponentStage wf allC orientation A noTwo marks).finalState
    let reader := data.section15MaintrWeakComponentReader wf allC orientation A noTwo marks d
    let steps := (data.incidence.section15MaintrCoreExecution A
      (data.incidence.section15XPlus orientation A) state.remaining).1
    Section15NativeCutTree data.incidence d
      (data.incidence.section15TraceFixedEndpoint data.layers d allC state.remaining
        (steps.map fun entry => (entry.1, entry.2.atoms)) state.data state.wellFormed state.stateMap reader) :=
  Eq.mp (congrArg (Section15NativeCutTree data.incidence d)
    (data.section15MaintrSelectiveUp_core_endpoint wf allC orientation w full noTwo connected marks d upper).symm)
    (data.section15MaintrUpTerminalNativeTree wf allC orientation noTwo marks d w full connected upper)

private theorem cast_leaves {source : RawIncidence} {n : ℕ}
    {first second : ToyCutReadOutput source n} (equal : first = second)
    (tree : Section15NativeCutTree source n first) :
    (Eq.mp (congrArg (Section15NativeCutTree source n) equal) tree).leaves = tree.leaves := by
  subst second
  rfl

/-- No terminal output value, reader or free-before-fixed position changes. -/
theorem section15MaintrSelectiveUp_tailTree_leaves :
    (data.section15MaintrSelectiveUp_tailTree wf allC orientation w full noTwo connected marks d upper).leaves =
      (data.section15MaintrUpTerminalNativeTree wf allC orientation noTwo marks d w full connected upper).leaves :=
  cast_leaves
    (data.section15MaintrSelectiveUp_core_endpoint wf allC orientation w full noTwo connected marks d upper).symm
    (data.section15MaintrUpTerminalNativeTree wf allC orientation noTwo marks d w full connected upper)

end
end Boltzmann.Molecule.MoleculeData
