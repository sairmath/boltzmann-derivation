module

public import Boltzmann.Molecule.Cutting.Section15MaintrOptionTwoNativeInventoryAccounting
public import Boltzmann.Molecule.Cutting.Section15OptionOneNativeInventory
public import Boltzmann.Molecule.Cutting.Section15MaintrDnCountsActual
public import Boltzmann.Molecule.Cutting.Section15MaintrUpCountsActual

/-!
# Deriving native Option 2 qualification from actual source invariants

Original native connectedness excludes empty ends once the original
base has an atom. The actual tree propagates this, WellFormed, all-C and
NoTwo. Elementary emitted leaves therefore contain exactly one ACTUAL
native component; retained atomless residuals contain none. These are
derived classifications, not supplied output-qualification hypotheses.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData
open RawIncidence
noncomputable section

/-- Native classification of the exact three retained executor fields,
derived from a real source cut tree and the existing elementary shapes. -/
theorem section15MaintrNativeTree_fields_classified (data : MoleculeData)
    (wf : data.WellFormed) (allC : data.IsCMolecule)
    (noTwo : data.incidence.NoTwoOvSegments) (native : Subsingleton data.incidence.MoleculeComponent)
    (a : data.incidence.Atom) (d : ℕ)
    (tree : Section15NativeCutTree data.incidence d ⟨data, id⟩)
    (read : Section15MacroReadResult data.incidence d)
    (actual : data.incidence.Section15MacroSweepResult ∅)
    (fields : read.forget = actual.dataFields)
    (retained : tree.leaves.Perm (read.outputs ++ read.sweepRemainders ++ [read.remainder]))
    (elementary : ∀ output ∈ actual.outputs,
      output.incidence.PieceIsElementary Finset.univ Finset.univ) :
    (∀ output ∈ read.outputs, Section15NativeCComponent output.1) ∧
      (∀ output ∈ read.sweepRemainders, IsEmpty output.1.incidence.MoleculeComponent) ∧
      IsEmpty read.remainder.1.incidence.MoleculeComponent := by
  have emitted := congrArg Prod.fst fields
  have inner := congrArg (fun fields => fields.2.1) fields
  have final := congrArg (fun fields => fields.2.2) fields
  dsimp only [Section15MacroReadResult.forget, Section15MacroSweepResult.dataFields] at emitted inner final
  have noEmpty := data.incidence.section15_native_connected_no_empty
    wf.linePathWellFormed wf.atomsHaveTwoBottomPorts native a
  have invariants := tree.leaves_invariants wf allC noTwo noEmpty
  refine ⟨?_, ?_, ?_⟩
  · intro output member
    have inTree := retained.mem_iff.mpr
      (List.mem_append_left _ (List.mem_append_left _ member))
    have facts := invariants output inTree
    have inActual : output.1 ∈ read.outputs.map Sigma.fst := List.mem_map.mpr ⟨output, member, rfl⟩
    rw [emitted] at inActual
    exact ⟨facts.1, facts.2.1, facts.2.2.1,
      output.1.toy_wholeElementary_moleculeComponent_card facts.1 facts.2.1 facts.2.2.2
        (elementary _ inActual)⟩
  · intro output member
    have inTree := retained.mem_iff.mpr
      (List.mem_append_left _ (List.mem_append_right _ member))
    have facts := invariants output inTree
    have inActual : output.1 ∈ read.sweepRemainders.map Sigma.fst := List.mem_map.mpr ⟨output, member, rfl⟩
    rw [inner] at inActual
    exact output.1.toy_emptyRemainder_moleculeComponent_isEmpty facts.1
      (actual.sweepRemaindersAtomless _ inActual) facts.2.2.2
  · have inTree := retained.mem_iff.mpr (List.mem_append_right _ (List.mem_singleton_self _))
    have facts := invariants read.remainder inTree
    apply read.remainder.1.toy_emptyRemainder_moleculeComponent_isEmpty facts.1 _ facts.2.2.2
    change read.remainder.1 = actual.remainder at final
    rw [final, actual.remainder_atomCount, Finset.card_empty]

variable (data : MoleculeData) (wf : data.WellFormed) (allC : data.IsCMolecule)
  (orientation : data.incidence.BondOrientationWellFormed)
  {A : Finset data.incidence.Atom} (w : data.incidence.Section15TransversalWitness A)
  (full : data.incidence.IsFull) (noTwo : data.incidence.NoTwoOvSegments)
  (connected : (data.incidence.bondSimpleGraph A).Preconnected)
  (marks : Finset data.incidence.Atom) (d : ℕ)

/-- Native UP outputs are the actual ordered leaves, with their proved original decoders. -/
def section15MaintrUpOptionTwoNativeOutputs
    (upper : (data.incidence.section15XPlus orientation A).Nonempty) :
    List (Section15NativeOutput data d) :=
  section15NativeDecorate
    (data.section15MaintrUpOptionTwoNativeTree wf allC orientation noTwo marks d w full connected upper).leaves
    ((data.section15MaintrUpOptionTwoNativeTree wf allC orientation noTwo marks d w full connected upper).leaves_origins
      (Section15NativeReadOrigin.initial data d))

theorem section15MaintrUpOptionTwoNativeOutputs_forget
    (upper : (data.incidence.section15XPlus orientation A).Nonempty) :
    (data.section15MaintrUpOptionTwoNativeOutputs wf allC orientation w full noTwo connected marks d upper).map Sigma.fst =
      (data.section15MaintrUpOptionTwoNativeTree wf allC orientation noTwo marks d w full connected upper).leaves :=
  section15NativeDecorate_forget _ _

/-- DN decoration keeps the very same original reader occurrence at every leaf. -/
def section15MaintrDnOptionTwoNativeOutputs
    (lower : (data.incidence.section15XMinus orientation A).Nonempty) :
    List (Section15NativeOutput data d) :=
  section15NativeDecorate
    (data.section15MaintrDnOptionTwoNativeTree wf allC orientation noTwo marks d w full connected lower).leaves
    ((data.section15MaintrDnOptionTwoNativeTree wf allC orientation noTwo marks d w full connected lower).leaves_origins
      (Section15NativeReadOrigin.initial data d))

theorem section15MaintrDnOptionTwoNativeOutputs_forget
    (lower : (data.incidence.section15XMinus orientation A).Nonempty) :
    (data.section15MaintrDnOptionTwoNativeOutputs wf allC orientation w full noTwo connected marks d lower).map Sigma.fst =
      (data.section15MaintrDnOptionTwoNativeTree wf allC orientation noTwo marks d w full connected lower).leaves :=
  section15NativeDecorate_forget _ _

/-- UP's emitted unique components and genuinely component-free residuals,
with original native connectedness rather than assumed output qualification. -/
theorem section15MaintrUpOptionTwoNative_fields_classified
    (upper : (data.incidence.section15XPlus orientation A).Nonempty)
    (native : Subsingleton data.incidence.MoleculeComponent) (nonempty : A.Nonempty)
    (attached : ∀ a : data.incidence.AtomIn w.plus, ∃ b : data.incidence.AtomIn w.plus, ∃ c ∈ A,
      data.incidence.SameBondComponentWithin w.plus a b ∧ data.incidence.Parent b.1 c) :
    let read := data.section15MaintrUpOptionTwoReadResult wf allC orientation w full noTwo connected upper marks d
    (∀ output ∈ read.outputs, Section15NativeCComponent output.1) ∧
      (∀ output ∈ read.sweepRemainders, IsEmpty output.1.incidence.MoleculeComponent) ∧
      IsEmpty read.remainder.1.incidence.MoleculeComponent := by
  let a := nonempty.choose
  exact data.section15MaintrNativeTree_fields_classified wf allC noTwo native a d _ _ _
    (data.section15MaintrUpOptionTwoReadResult_forget wf allC orientation w full noTwo connected upper marks d)
    (data.section15MaintrUpOptionTwoNativeTree_retained_perm wf allC orientation noTwo marks d w full connected upper)
    (data.section15MaintrUpOptionTwo_structural_counts_of_noTwo wf allC orientation w full noTwo
      connected upper marks (data.section15OptionOne_native_bond_preconnected wf allC native) nonempty attached).1

/-- DN classification is derived on its own original-incidence tree and readers. -/
theorem section15MaintrDnOptionTwoNative_fields_classified
    (lower : (data.incidence.section15XMinus orientation A).Nonempty)
    (native : Subsingleton data.incidence.MoleculeComponent) (nonempty : A.Nonempty)
    (attached : ∀ a : data.incidence.AtomIn w.minus, ∃ b : data.incidence.AtomIn w.minus, ∃ c ∈ A,
      data.incidence.SameBondComponentWithin w.minus a b ∧ data.incidence.Parent c b.1) :
    let read := data.section15MaintrDnOptionTwoReadResult wf allC orientation w full noTwo connected lower marks d
    (∀ output ∈ read.outputs, Section15NativeCComponent output.1) ∧
      (∀ output ∈ read.sweepRemainders, IsEmpty output.1.incidence.MoleculeComponent) ∧
      IsEmpty read.remainder.1.incidence.MoleculeComponent := by
  let a := nonempty.choose
  exact data.section15MaintrNativeTree_fields_classified wf allC noTwo native a d _ _ _
    (data.section15MaintrDnOptionTwoReadResult_forget wf allC orientation w full noTwo connected lower marks d)
    (data.section15MaintrDnOptionTwoNativeTree_retained_perm wf allC orientation noTwo marks d w full connected lower)
    (data.section15MaintrDnOptionTwo_structural_counts_of_noTwo wf allC orientation w full noTwo
      connected lower marks (data.section15OptionOne_native_bond_preconnected wf allC native) nonempty attached).1

end
end Boltzmann.Molecule.MoleculeData
