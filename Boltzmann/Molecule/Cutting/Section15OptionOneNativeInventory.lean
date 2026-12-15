module

public import Boltzmann.Molecule.Cutting.Section15OptionOneNativeInventoryTree
public import Boltzmann.Molecule.Cutting.Section15OptionOneFullWeakGain
public import Boltzmann.Molecule.Cutting.Section15NativeCounts
public import Boltzmann.Molecule.Cutting.Section15NativeExecutionProvenance
public import Boltzmann.Molecule.Cutting.Section15ResidualExecutions
public import Boltzmann.Molecule.Section15NativeConnectivity

/-!
# Complete native Option 1 inventory in actual cut order

Source: Definitions 8.16, 9.4 and 15.9. Every actual inner/final residual
is retained at its genuine tree position. Original native connectedness
and a nonempty base exclude original empty ends. Existing structural
Option 1 theorems then give one native component for emitted outputs,
whereas the separately retained residuals have no native component.
Fullness and NoTwo remain explicit source inputs, not external axioms.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData
noncomputable section
open Classical RawIncidence

/-- True native connectedness gives whole original bond connectedness in
the all-C setting. No unproved equivalence of atom and edge carriers is used. -/
theorem section15OptionOne_native_bond_preconnected (data : MoleculeData)
    (wf : data.WellFormed) (allC : data.IsCMolecule)
    (native : Subsingleton data.incidence.MoleculeComponent) :
    (data.incidence.bondSimpleGraph Finset.univ).Preconnected := by
  let M := data.incidence
  have ov := M.section15_native_connected_isOvConnected
    wf.linePathWellFormed wf.atomsHaveTwoBottomPorts native
  intro a b
  apply (M.bondSimpleGraph_reachable_iff Finset.univ a b).mpr
  have lifted : Relation.ReflTransGen
      (fun x y : M.AtomIn Finset.univ => M.BondAdjacent x.1 y.1) a b :=
    Relation.ReflTransGen.lift (fun c => (⟨c, Finset.mem_univ c⟩ : M.AtomIn Finset.univ))
      (fun _ _ adjacent => by
        simpa only [OvAdjacent, BondAdjacent, M.toy_ovParent_iff_parent wf.linePathWellFormed allC]
          using adjacent) a.1 b.1 (ov a.1 a.2 b.1 b.2)
  apply Relation.EqvGen.reflTransGen_le_eqvGen _
  exact lifted

def section15OptionOneNativeTree (data : MoleculeData) (wf : data.WellFormed)
    (allC : data.IsCMolecule) {A : Finset data.incidence.Atom}
    (w : data.incidence.Section15TransversalWitness A) (direction : Section15SweepDirection)
    (d : ℕ) : Section15NativeCutTree data.incidence d ⟨data, id⟩ :=
  data.incidence.section15NativeMacroFinishTree allC Finset.univ data wf
    data.incidence.toyCutInitialStateMap (section15MaintrOptionOneMacros w direction)
    (match direction with | .up => .down | .down => .up) data.incidence d id

/-- Exact interleaved leaves, decorated by the ORIGINAL coordinate maps. -/
def section15OptionOneNativeOutputs (data : MoleculeData) (wf : data.WellFormed)
    (allC : data.IsCMolecule) {A : Finset data.incidence.Atom}
    (w : data.incidence.Section15TransversalWitness A) (direction : Section15SweepDirection)
    (d : ℕ) : List (Section15NativeOutput data d) :=
  section15NativeDecorate (data.section15OptionOneNativeTree wf allC w direction d).leaves
    ((data.section15OptionOneNativeTree wf allC w direction d).leaves_origins
      (Section15NativeReadOrigin.initial data d))

theorem section15OptionOneNativeOutputs_forget (data : MoleculeData) (wf : data.WellFormed)
    (allC : data.IsCMolecule) {A : Finset data.incidence.Atom}
    (w : data.incidence.Section15TransversalWitness A) (direction : Section15SweepDirection)
    (d : ℕ) :
    (data.section15OptionOneNativeOutputs wf allC w direction d).map Sigma.fst =
      (data.section15OptionOneNativeTree wf allC w direction d).leaves :=
  section15NativeDecorate_forget _ _

/-- The actual emitted output list, with its exact readers and relative
order, embeds in the correctly interleaved complete native inventory. -/
theorem section15OptionOneNativeOutputs_emitted_sublist (data : MoleculeData) (wf : data.WellFormed)
    (allC : data.IsCMolecule) {A : Finset data.incidence.Atom}
    (w : data.incidence.Section15TransversalWitness A) (direction : Section15SweepDirection)
    (d : ℕ) :
    (data.section15MaintrOptionOneReadOutputs wf allC w direction d).Sublist
      ((data.section15OptionOneNativeOutputs wf allC w direction d).map Sigma.fst) := by
  rw [section15OptionOneNativeOutputs_forget]
  exact data.incidence.section15NativeMacroFinishTree_outputs_sublist allC Finset.univ data wf
    data.incidence.toyCutInitialStateMap (section15MaintrOptionOneMacros w direction) _ data.incidence d id

/-- All three exact retained executor fields occur with the same
multiplicities, but only the LEFT side is the true cut order. -/
theorem section15OptionOneNativeOutputs_retained_perm (data : MoleculeData) (wf : data.WellFormed)
    (allC : data.IsCMolecule) {A : Finset data.incidence.Atom}
    (w : data.incidence.Section15TransversalWitness A) (direction : Section15SweepDirection)
    (d : ℕ) :
    let result := data.section15MaintrOptionOneReadResult wf allC w direction d
    ((data.section15OptionOneNativeOutputs wf allC w direction d).map Sigma.fst).Perm
      (result.outputs ++ result.sweepRemainders ++ [result.remainder]) := by
  rw [section15OptionOneNativeOutputs_forget]
  exact data.incidence.section15NativeMacroFinishTree_leaves_perm allC Finset.univ data wf
    data.incidence.toyCutInitialStateMap (section15MaintrOptionOneMacros w direction) _ data.incidence d id

/-- Native qualification is DERIVED from the actual original input and
existing normalized Option 1 outputs, not assumed for the final leaves. -/
theorem section15OptionOneNativeOutputs_qualified (data : MoleculeData)
    (wf : data.WellFormed) (allC : data.IsCMolecule) (full : data.incidence.IsFull)
    (noTwo : data.incidence.NoTwoOvSegments)
    (native : Subsingleton data.incidence.MoleculeComponent)
    (orientation : data.incidence.BondOrientationWellFormed)
    {A : Finset data.incidence.Atom} (w : data.incidence.Section15TransversalWitness A)
    (nonempty : A.Nonempty) (connected : (data.incidence.bondSimpleGraph A).Preconnected)
    (direction : Section15SweepDirection) (d : ℕ) :
    let normalized := match direction with
      | .up => data.incidence.section15NormalizeTransversal w
      | .down => data.incidence.section15NormalizeTransversalBelow w
    ∀ output ∈ data.section15OptionOneNativeOutputs wf allC normalized direction d,
      Section15NativeCComponent output.1.1 ∨ IsEmpty output.1.1.incidence.MoleculeComponent := by
  dsimp only
  let normalized := match direction with
      | .up => data.incidence.section15NormalizeTransversal w
      | .down => data.incidence.section15NormalizeTransversalBelow w
  let result := data.section15MaintrOptionOneReadResult wf allC normalized direction d
  have fields := data.section15MaintrOptionOneReadResult_forget wf allC normalized direction d
  have emitted : result.outputs.map Sigma.fst =
      (data.section15MaintrOptionOneExecution wf allC normalized direction).outputs :=
    congrArg Prod.fst fields
  have inner : result.sweepRemainders.map Sigma.fst =
      (data.section15MaintrOptionOneExecution wf allC normalized direction).sweepRemainders :=
    congrArg (fun fields => fields.2.1) fields
  have final : result.remainder.1 =
      (data.section15MaintrOptionOneExecution wf allC normalized direction).remainder :=
    congrArg (fun fields => fields.2.2) fields
  have shapes := data.section15MaintrOptionOne_normalized_counts_of_noTwo wf allC orientation full noTwo
    (data.section15OptionOne_native_bond_preconnected wf allC native) w nonempty connected direction
  have residuals := data.section15Residual_optionOne wf allC normalized nonempty direction
  obtain ⟨a, _⟩ := nonempty
  have noEmpty := data.incidence.section15_native_connected_no_empty
    wf.linePathWellFormed wf.atomsHaveTwoBottomPorts native a
  have invariants := (data.section15OptionOneNativeTree wf allC normalized direction d).leaves_invariants
    wf allC noTwo noEmpty
  have perm := data.section15OptionOneNativeOutputs_retained_perm wf allC normalized direction d
  intro output member
  have readMember : output.1 ∈
      (data.section15OptionOneNativeOutputs wf allC normalized direction d).map Sigma.fst :=
    List.mem_map.mpr ⟨output, member, rfl⟩
  have treeMember := readMember
  rw [section15OptionOneNativeOutputs_forget] at treeMember
  have invariant := invariants output.1 treeMember
  have retained := perm.mem_iff.mp readMember
  rcases List.mem_append.mp retained with member | member
  · rcases List.mem_append.mp member with member | member
    · have actual : output.1.1 ∈ result.outputs.map Sigma.fst :=
        List.mem_map.mpr ⟨output.1, member, rfl⟩
      rw [emitted] at actual
      exact Or.inl ⟨invariant.1, invariant.2.1, invariant.2.2.1,
        output.1.1.toy_wholeElementary_moleculeComponent_card invariant.1 invariant.2.1
          invariant.2.2.2 (shapes.elementary _ actual)⟩
    · have actual : output.1.1 ∈ result.sweepRemainders.map Sigma.fst :=
        List.mem_map.mpr ⟨output.1, member, rfl⟩
      rw [inner] at actual
      exact Or.inr (residuals.1 _ actual)
  · have equal := congrArg Sigma.fst (List.mem_singleton.mp member)
    rw [final] at equal
    exact Or.inr (equal ▸ residuals.2)

/-- A type-enforced complete inventory on the SAME original source.
Normalization changes only the transversal sides, not its base atoms. -/
def section15OptionOneQualifiedNativeInventory (data : MoleculeData)
    (wf : data.WellFormed) (allC : data.IsCMolecule) (full : data.incidence.IsFull)
    (noTwo : data.incidence.NoTwoOvSegments)
    (native : Subsingleton data.incidence.MoleculeComponent)
    (orientation : data.incidence.BondOrientationWellFormed)
    {A : Finset data.incidence.Atom} (w : data.incidence.Section15TransversalWitness A)
    (nonempty : A.Nonempty) (connected : (data.incidence.bondSimpleGraph A).Preconnected)
    (direction : Section15SweepDirection) (d : ℕ) : Section15QualifiedNativeInventory data d :=
  ⟨data.section15OptionOneNativeOutputs wf allC
    (match direction with
      | .up => data.incidence.section15NormalizeTransversal w
      | .down => data.incidence.section15NormalizeTransversalBelow w) direction d,
    data.section15OptionOneNativeOutputs_qualified wf allC full noTwo native orientation w
      nonempty connected direction d⟩

end
end Boltzmann.Molecule.MoleculeData
