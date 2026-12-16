module

public import Boltzmann.Molecule.Cutting.Section15GrowthNativePlan
public import Boltzmann.Molecule.Cutting.Section15NativeCounts
public import Boltzmann.Molecule.Cutting.Section15NativeExecutionProvenance
public import Boltzmann.Molecule.Cutting.ToyCutWholeComponent
public import Boltzmann.Molecule.Cutting.ToyCutEmptyRemainder
public import Boltzmann.Molecule.Section15NativeAtomComponent

/-!
# Qualified complete native inventory of the actual growth tree

Source: Definitions8.16 and9.4, Proposition15.1 case(1), page186.
Every output is an actual leaf with its inherited original reader and
provenance. Native connectedness of the original nonempty molecule excludes
original empty ends; actual cuts preserve their exclusion. Elementary
emitted leaves therefore have exactly one native component. The terminal
fixed leaf has zero atoms AND no empty ends, so its native component carrier
is truly empty. No leaf is deleted to obtain these conclusions.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData
noncomputable section
open Classical RawIncidence

variable (data : MoleculeData) (wf : data.WellFormed)
  (allC : data.IsCMolecule) (full : data.incidence.IsFull)
  (noTwo : data.incidence.NoTwoOvSegments)
  {h : data.incidence.BondOrientationWellFormed}
  {n m : data.incidence.Atom} {A : Finset data.incidence.Atom}
  {added : List data.incidence.Atom} (plan : data.incidence.Section15GrowthExecutionPlan h A)
  (growth : data.incidence.Section15OneBondGrowth h {n} added A)
  (w : data.incidence.Section15TransversalWitness A)
  (active : m ∈ data.incidence.section15XZero h A) (d : ℕ)

def section15GrowthNativeOutputs : List (Section15NativeOutput data d) :=
  let attached := data.section15GrowthNativeExecution wf allC full noTwo plan growth w active d
  section15NativeDecorate attached.tree.leaves
    (attached.tree.leaves_origins (Section15NativeReadOrigin.initial data d))

theorem section15GrowthNativeOutputs_forget :
    (data.section15GrowthNativeOutputs wf allC full noTwo plan growth w active d).map Sigma.fst =
      (data.section15GrowthNativeExecution wf allC full noTwo plan growth w active d).tree.leaves :=
  section15NativeDecorate_forget _
    ((data.section15GrowthNativeExecution wf allC full noTwo plan growth w active d).tree.leaves_origins
      (Section15NativeReadOrigin.initial data d))

/-- Exact list identity, not permutation or equal cardinality. The final
fixed remainder is retained at the last free-before-fixed leaf position. -/
theorem section15GrowthNativeOutputs_data :
    (data.section15GrowthNativeOutputs wf allC full noTwo plan growth w active d).map
      (fun output => output.1.1) =
      (data.section15GrowthExecution wf allC full noTwo plan growth w active).outputs ++
        [(data.section15GrowthExecution wf allC full noTwo plan growth w active).remainder] := by
  have identity := congrArg (List.map Sigma.fst)
    (data.section15GrowthNativeOutputs_forget wf allC full noTwo plan growth w active d)
  rw [List.map_map] at identity
  exact identity.trans
    (data.section15GrowthNativeExecution wf allC full noTwo plan growth w active d).leaves_data

theorem section15GrowthNativeOutputs_invariants
    (native : Subsingleton data.incidence.MoleculeComponent) :
    ∀ output ∈ data.section15GrowthNativeOutputs wf allC full noTwo plan growth w active d,
      output.1.1.WellFormed ∧ output.1.1.IsCMolecule ∧
        output.1.1.incidence.NoTwoOvSegments ∧ output.1.1.incidence.emptyEndEdges = ∅ := by
  have noEmpty := data.incidence.section15_native_connected_no_empty
    wf.linePathWellFormed wf.atomsHaveTwoBottomPorts native n
  have invariant := (data.section15GrowthNativeExecution wf allC full noTwo plan growth w active d).tree.leaves_invariants
    wf allC noTwo noEmpty
  intro output member
  have readMember : output.1 ∈
      (data.section15GrowthNativeOutputs wf allC full noTwo plan growth w active d).map Sigma.fst :=
    List.mem_map.mpr ⟨output, member, rfl⟩
  rw [data.section15GrowthNativeOutputs_forget] at readMember
  exact invariant output.1 readMember

include d in
/-- Zero atoms alone is not used: the no-empty-edge conclusion comes
from the actual final tree leaf and inherited native connectedness. -/
theorem section15GrowthNative_remainder_empty
    (native : Subsingleton data.incidence.MoleculeComponent) :
    IsEmpty (data.section15GrowthExecution wf allC full noTwo plan growth w active).remainder.incidence.MoleculeComponent := by
  let attached := data.section15GrowthNativeExecution wf allC full noTwo plan growth w active d
  let actual := data.section15GrowthExecution wf allC full noTwo plan growth w active
  have noEmpty := data.incidence.section15_native_connected_no_empty
    wf.linePathWellFormed wf.atomsHaveTwoBottomPorts native n
  have member : (⟨actual.remainder, attached.remainderReader⟩ : ToyCutReadOutput data.incidence d) ∈
      attached.tree.leaves := by
    rw [attached.leaves_eq]
    exact List.mem_append_right _ (List.mem_singleton_self _)
  have invariant := attached.tree.leaves_invariants wf allC noTwo noEmpty _ member
  have exhausted := (data.section15GrowthExecution_spec wf allC full noTwo plan growth w active).2
  exact actual.remainder.toy_emptyRemainder_moleculeComponent_isEmpty
    actual.remainderWellFormed exhausted invariant.2.2.2

theorem section15GrowthNativeOutputs_qualified
    (native : Subsingleton data.incidence.MoleculeComponent) :
    ∀ output ∈ data.section15GrowthNativeOutputs wf allC full noTwo plan growth w active d,
      Section15NativeCComponent output.1.1 ∨ IsEmpty output.1.1.incidence.MoleculeComponent := by
  have profile := (data.section15GrowthExecution_spec wf allC full noTwo plan growth w active).1
  have invariant := data.section15GrowthNativeOutputs_invariants wf allC full noTwo plan growth w active d native
  have terminal := data.section15GrowthNative_remainder_empty wf allC full noTwo plan growth w active d native
  intro output member
  have facts := invariant output member
  have dataMember : output.1.1 ∈
      (data.section15GrowthNativeOutputs wf allC full noTwo plan growth w active d).map
        (fun output => output.1.1) := List.mem_map.mpr ⟨output, member, rfl⟩
  rw [data.section15GrowthNativeOutputs_data] at dataMember
  rcases List.mem_append.mp dataMember with emitted | final
  · exact Or.inl ⟨facts.1, facts.2.1, facts.2.2.1,
      output.1.1.toy_wholeElementary_moleculeComponent_card facts.1 facts.2.1 facts.2.2.2
        (profile.2.2.2.2 _ emitted).1⟩
  · exact Or.inr (List.mem_singleton.mp final ▸ terminal)

def section15GrowthQualifiedNativeInventory
    (native : Subsingleton data.incidence.MoleculeComponent) : Section15QualifiedNativeInventory data d :=
  ⟨data.section15GrowthNativeOutputs wf allC full noTwo plan growth w active d,
    data.section15GrowthNativeOutputs_qualified wf allC full noTwo plan growth w active d native⟩

end
end Boltzmann.Molecule.MoleculeData
